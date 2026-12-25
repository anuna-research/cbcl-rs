//! Only preinstalled code is compiled. Messages supply a signed identifier,
//! an instruction allowance and typed data, never executable bytes.
use alloc::string::String;
use cbcl_core::multihash;
use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Trap {
    FuelExhausted(u64),
    Execution,
}

use wasmi::{Config, Engine, Linker, Module, Store, StoreLimitsBuilder};

// Cargo feature unification must never change the value-copy tariff,
// stack capacity or accepted instructions of the v1 profile.
const _: () = assert!(core::mem::size_of::<wasmi::core::UntypedVal>() == 8);

const PROFILE: &[u8] = b"cbcl-witness-wasm-v1\0wasmi-0.46.0\0postcard-1.1.3\0";
const PROFILE_V2: &[u8] = b"cbcl-witness-wasm-v2\0wasmi-0.46.0\0postcard-1.1.3\0";
pub const MAX_REQUEST: usize = 2 << 20;

/// A prevalidated executable whose identity includes the cost model and ABI.
pub struct LanguageModule {
    semantics: String,
    module: Module,
    uses_signer: bool,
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
        let uses_signer = module.get_export("cbcl_run_v2").is_some();
        if uses_signer && module.get_export("cbcl_run").is_some() {
            return Err("ambiguous witness ABI version".into());
        }
        let digest = Sha256::new()
            .chain_update(if uses_signer { PROFILE_V2 } else { PROFILE })
            .chain_update(bytes)
            .finalize();
        Ok(Self {
            semantics: multihash::encode(&digest.into()),
            module,
            uses_signer,
            reasons: &[],
        })
    }

    /// Local display labels for optional one-based guest reason codes.
    /// Neither the labels nor the codes participate in the verdict.
    pub fn with_reasons(mut self, reasons: &'static [&'static str]) -> Self {
        self.reasons = reasons;
        self
    }

    /// Whether the pinned ABI includes the independently authenticated signer.
    pub fn uses_signer(&self) -> bool {
        self.uses_signer
    }

    pub fn semantics(&self) -> &str {
        &self.semantics
    }

    /// Run one encoded request. The policy layer checks the signed profile
    /// identity and reserves fuel before making this call.
    pub fn run(&self, bytes: &[u8], fuel: u64) -> Result<Output, Trap> {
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
        let trap = |e: wasmi::Error| match e.as_trap_code() {
            Some(wasmi::core::TrapCode::OutOfFuel) => Trap::FuelExhausted(fuel),
            _ => Trap::Execution,
        };
        store.set_fuel(fuel).map_err(trap)?;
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
        let run = instance
            .get_typed_func::<(), i32>(
                &store,
                if self.uses_signer {
                    "cbcl_run_v2"
                } else {
                    "cbcl_run"
                },
            )
            .map_err(trap)?;
        let offset = alloc.call(&mut store, bytes.len() as u32).map_err(trap)? as usize;
        if offset.checked_add(bytes.len()).ok_or(Trap::Execution)? > memory.data_size(&store) {
            return Err(Trap::Execution);
        }
        memory
            .write(&mut store, offset, bytes)
            .map_err(|_| Trap::Execution)?;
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
