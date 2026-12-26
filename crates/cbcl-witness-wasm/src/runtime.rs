//! Preinstalled code runs in a fresh, metered store per obligation.
use alloc::string::String;
use cbcl_core::multihash;
use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Trap {
    FuelExhausted(u64),
    Execution,
}

use wasmi::{
    Config, Engine, Instance, Linker, Memory, Module, Store, StoreLimits, StoreLimitsBuilder,
};
mod inspect;
pub use inspect::InspectionError;

fn trap(e: wasmi::Error) -> Trap {
    match e.as_trap_code() {
        Some(wasmi::core::TrapCode::OutOfFuel) => Trap::FuelExhausted(FUEL),
        _ => Trap::Execution,
    }
}

// Cargo feature unification must never change the value-copy tariff,
// stack capacity or accepted instructions of the v3 profile.
const _: () = assert!(core::mem::size_of::<wasmi::core::UntypedVal>() == 8);

const PROFILE: &[u8] = b"cbcl-witness-wasm-v3\0wasmi-0.46.0\0postcard-1.1.3\0";
const FUEL: u64 = 100_000_000;
pub const MAX_REQUEST: usize = 2 << 20;

/// A prevalidated executable whose identity includes the cost model and ABI.
pub struct LanguageModule {
    semantics: String,
    pinned_entry: bool,
    module: Module,
    reasons: &'static [&'static str],
}

type Output = (i32, Option<(u32, &'static str)>);

impl LanguageModule {
    pub fn new(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > 2 << 20 {
            return Err("oversize language module".into());
        }
        let mut config = Config::default();
        config
            .consume_fuel(true)
            .wasm_multi_memory(false)
            .wasm_memory64(false);
        deterministic_ops(bytes)?;
        let engine = Engine::new(&config);
        let module = Module::new(&engine, bytes).map_err(|e| alloc::format!("{e}"))?;
        if module.imports().next().is_some() {
            return Err("witness modules cannot import host functions".into());
        }
        // Preserve the wire and identity of every existing cbcl_run guest.
        // Recursive interpreters need their own trusted pin to identify
        // compatible nested calls. Never accept it from the supplied proof.
        let pinned_entry = module.get_export("cbcl_run").is_none();
        if pinned_entry && module.get_export("cbcl_run_pinned").is_none() {
            return Err("missing cbcl_run export".into());
        }
        let mut profile = Sha256::new().chain_update(PROFILE);
        if pinned_entry {
            profile.update(b"cbcl_run_pinned-v1\0");
        }
        let digest = profile
            .chain_update(FUEL.to_be_bytes())
            .chain_update(bytes)
            .finalize();
        Ok(Self {
            pinned_entry,
            semantics: multihash::encode(&digest.into()),
            module,
            reasons: &[],
        })
    }

    /// Local display labels for optional one-based guest reason codes.
    /// Neither the labels nor the codes participate in the verdict.
    pub fn with_reasons(mut self, reasons: &'static [&'static str]) -> Self {
        self.reasons = reasons;
        self
    }

    pub fn semantics(&self) -> &str {
        &self.semantics
    }

    /// Check the pin before executing. Only the verdict affects admission.
    pub fn explain(&self, request: &Request<'_>) -> (Verdict, Option<&'static str>) {
        let rule = request.obligation;
        if rule.pin != self.semantics() {
            return (Verdict::Unknown, Some("pinned verifier unavailable"));
        }
        // Encode directly into a bounded slice in abi::Request field order.
        let mut buffer = alloc::vec![0u8; MAX_REQUEST];
        let input = (
            rule.language,
            rule.policy,
            request.scope,
            request.signer,
            request.simple,
            request.cast,
            request.statement,
            request.evidence,
        );
        let encoded = if self.pinned_entry {
            postcard::to_slice(&(self.semantics(), input), &mut buffer)
        } else {
            postcard::to_slice(&input, &mut buffer)
        };
        let Ok(bytes) = encoded else {
            return (Verdict::Invalid, Some("witness request too large"));
        };
        match self.run(bytes) {
            Ok((2, _)) => (Verdict::Valid, None),
            Ok((1, reason)) => (Verdict::Unknown, reason.map(|(_, label)| label)),
            Ok((_, reason)) => (Verdict::Invalid, reason.map(|(_, label)| label)),
            Err(Trap::FuelExhausted(_)) => (Verdict::Invalid, Some("verifier exhausted fuel")),
            Err(Trap::Execution) => (Verdict::Invalid, Some("verifier trapped")),
        }
    }

    fn prepare(&self, bytes: &[u8]) -> Result<(Store<StoreLimits>, Instance, Memory), Trap> {
        if bytes.len() > MAX_REQUEST {
            return Err(Trap::Execution);
        }
        // Each entry point, including the guest allocator, shares a single
        // store. There are no unmetered native calls and no retained globals.
        let limits = StoreLimitsBuilder::new()
            .memory_size(16 << 20)
            .table_elements(4096)
            .memories(1)
            .tables(1)
            .instances(1)
            .trap_on_grow_failure(true)
            .build();
        let engine = self.module.engine();
        let mut store = Store::new(engine, limits);
        store.limiter(|limits| limits);
        store.set_fuel(FUEL).map_err(trap)?;
        let instance = Linker::new(engine)
            .instantiate(&mut store, &self.module)
            .map_err(trap)?
            .ensure_no_start(&mut store)
            .map_err(|_| Trap::Execution)?;
        let memory = instance
            .get_memory(&store, "memory")
            .ok_or(Trap::Execution)?;
        let alloc = instance
            .get_typed_func::<u32, u32>(&store, "cbcl_buffer")
            .map_err(trap)?;
        let offset = alloc.call(&mut store, bytes.len() as u32).map_err(trap)? as usize;
        if offset.checked_add(bytes.len()).ok_or(Trap::Execution)? > memory.data_size(&store) {
            return Err(Trap::Execution);
        }
        memory
            .write(&mut store, offset, bytes)
            .map_err(|_| Trap::Execution)?;
        Ok((store, instance, memory))
    }

    fn run(&self, bytes: &[u8]) -> Result<Output, Trap> {
        let (mut store, instance, memory) = self.prepare(bytes)?;
        let run = instance
            .get_typed_func::<(), i32>(
                &store,
                if self.pinned_entry {
                    "cbcl_run_pinned"
                } else {
                    "cbcl_run"
                },
            )
            .map_err(trap)?;
        let value = run.call(&mut store, ()).map_err(trap)?;
        // Read only a fixed-size code after the metered call. A missing or
        // malformed extension has no bearing on its return value.
        let reason = || {
            if value == 2 || self.reasons.is_empty() {
                return None;
            }
            let offset = instance
                .get_global(&store, "cbcl_reason")?
                .get(&store)
                .i32()? as u32;
            let mut buf = [0; 4];
            memory.read(&store, offset as usize, &mut buf).ok()?;
            let code = u32::from_le_bytes(buf);
            let message = self.reasons.get(code.checked_sub(1)? as usize)?;
            Some((code, *message))
        };
        Ok((value, reason()))
    }
}

// Float data can cross the typed ABI. No operation can manufacture a
// platform-dependent NaN payload. SIMD, threads and imports are disabled.
fn deterministic_ops(bytes: &[u8]) -> Result<(), String> {
    use wasmparser::{Operator::*, Parser, Payload};
    let bad = |e: wasmparser::BinaryReaderError| alloc::format!("{e}");
    for payload in Parser::new(0).parse_all(bytes) {
        let body = match payload.map_err(bad)? {
            Payload::MemorySection(memories) => {
                // A 4 GiB grow must fail identically even on 32-bit hosts.
                for memory in memories {
                    if !matches!(memory.map_err(bad)?.maximum, Some(0..=256)) {
                        return Err("witness memory requires a maximum of at most 256 pages".into());
                    }
                }
                continue;
            }
            Payload::CodeSectionEntry(body) => body,
            _ => continue,
        };
        for op in body.get_operators_reader().map_err(bad)? {
            if matches!(
                op.map_err(bad)?,
                F32Add
                    | F32Sub
                    | F32Mul
                    | F32Div
                    | F32Min
                    | F32Max
                    | F64Add
                    | F64Sub
                    | F64Mul
                    | F64Div
                    | F64Min
                    | F64Max
                    | F32Ceil
                    | F32Floor
                    | F32Trunc
                    | F32Nearest
                    | F32Sqrt
                    | F64Ceil
                    | F64Floor
                    | F64Trunc
                    | F64Nearest
                    | F64Sqrt
                    | F32DemoteF64
                    | F64PromoteF32
            ) {
                return Err("floating-point arithmetic is unavailable in witnesses".into());
            }
        }
    }
    Ok(())
}

use cbcl_core::witness::{Request, Verdict, Verifier};

impl Verifier for LanguageModule {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        self.explain(request).0
    }
}
impl Verifier for &LanguageModule {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        self.explain(request).0
    }
}

/// Resolve each leaf by exact pin. Unavailable alternatives stay unknown.
pub struct Modules<'a>(pub &'a [&'a LanguageModule]);

impl Verifier for Modules<'_> {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        self.0
            .iter()
            .find(|m| m.semantics() == request.obligation.pin)
            .map_or(Verdict::Unknown, |m| m.verify(request))
    }
}
