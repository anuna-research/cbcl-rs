//! Only preinstalled code is compiled. Messages supply a signed identifier,
//! an instruction allowance and typed data, never executable bytes.
use super::*;
use serde::{Serialize, Serializer};
use wasmi::{Config, Engine, Linker, Module, Store, StoreLimitsBuilder};

// Cargo feature unification must never change the value-copy tariff,
// stack capacity or accepted instructions of the v1 profile.
const _: () = assert!(core::mem::size_of::<wasmi::core::UntypedVal>() == 8);

const PROFILE: &[u8] = b"cbcl-witness-wasm-v1\0wasmi-0.46.0\0postcard-1.1.3\0";
const MAX_REQUEST: usize = 2 << 20;

/// A prevalidated executable whose identity includes the cost model and ABI.
pub struct LanguageModule {
    semantics: String,
    module: Module,
}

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
        let digest = Sha256::new()
            .chain_update(PROFILE)
            .chain_update(bytes)
            .finalize();
        Ok(Self {
            semantics: multihash::encode(&digest.into()),
            module,
        })
    }

    pub fn semantics(&self) -> &str {
        &self.semantics
    }

    pub(super) fn execute(
        &self,
        lang: &Language<'_>,
        request: Option<&LanguageCheck<'_>>,
    ) -> Verdict {
        let call = if let Some(r) = request {
            let evidence = match r.attachment.map(|x| r.objects.resolve(x)).transpose() {
                Ok(value) => value,
                Err(v) => return v,
            };
            Some((&r.bindings, &r.inputs, r.statement, r.subject, evidence))
        } else {
            None
        };
        // The slice writer stops at the ABI limit even for a large snapshot.
        // Encode borrowed inputs in the field order of abi::Request.
        let data = (
            lang.name,
            lang.declarations,
            lang.goal,
            lang.scope,
            Sequence(lang.input_names()),
            call,
        );
        let mut buffer = vec![0; MAX_REQUEST];
        let Ok(bytes) = postcard::to_slice(&data, &mut buffer) else {
            return Invalid;
        };
        let verdict = self.run(bytes, lang.fuel);
        if request.is_none() && verdict == Unknown {
            Invalid
        } else {
            verdict
        }
    }

    fn run(&self, bytes: &[u8], fuel: u64) -> Verdict {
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
        let mut invoke = || -> Option<i32> {
            store.set_fuel(fuel).ok()?;
            let instance = Linker::new(engine)
                .instantiate(&mut store, &self.module)
                .ok()?
                .ensure_no_start(&mut store)
                .ok()?;
            let memory = instance.get_memory(&store, "memory")?;
            let alloc = instance
                .get_typed_func::<u32, u32>(&store, "cbcl_buffer")
                .ok()?;
            let run = instance
                .get_typed_func::<(), i32>(&store, "cbcl_run")
                .ok()?;
            let offset = alloc.call(&mut store, bytes.len() as u32).ok()?;
            let offset = usize::try_from(offset).ok()?;
            if offset.checked_add(bytes.len())? > memory.data_size(&store) {
                return None;
            }
            memory.write(&mut store, offset, bytes).ok()?;
            run.call(&mut store, ()).ok()
        };
        match invoke() {
            Some(2) => Valid,
            Some(1) => Unknown,
            _ => Invalid,
        }
    }
}

struct Sequence<I>(I);
impl<I: Iterator + Clone> Serialize for Sequence<I>
where
    I::Item: Serialize,
{
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.clone())
    }
}

impl Serialize for SetInput<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Literal(atoms) => {
                serializer.serialize_newtype_variant("Input", 0, "Literal", atoms)
            }
            Self::Snapshot(set) => serializer.serialize_newtype_variant(
                "Input",
                1,
                "Snapshot",
                &(set.element_type(), Sequence(set.members.values())),
            ),
        }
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
