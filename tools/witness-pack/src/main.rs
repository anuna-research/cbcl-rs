//! Retain only the CBCL ABI. Transitive dependencies export unused JS glue.
fn main() {
    let path = std::env::args_os().nth(1).unwrap();
    let mut module = walrus::ModuleConfig::new()
        .generate_producers_section(false)
        .parse_file(&path)
        .unwrap();
    let discard: Vec<_> = module
        .exports
        .iter()
        .filter(|e| {
            !matches!(
                e.name.as_str(),
                "cbcl_buffer"
                    | "cbcl_run"
                    | "cbcl_run_pinned"
                    | "cbcl_describe"
                    | "cbcl_check"
                    | "memory"
                    | "cbcl_reason"
            )
        })
        .map(|e| e.id())
        .collect();
    for id in discard {
        module.exports.delete(id);
    }
    walrus::passes::gc::run(&mut module);
    // The transitive chrono dependency links wasm-bindgen's exception path.
    // An exception always traps. No JavaScript environment is available.
    if let Ok(throw) = module.imports.get_func(
        "__wbindgen_placeholder__",
        "__wbg___wbindgen_throw_6ddd609b62940d55",
    ) {
        module
            .replace_imported_func(throw, |(body, _)| {
                body.unreachable();
            })
            .unwrap();
    }
    for import in module.imports.iter() {
        eprintln!("unexpected import {}.{}", import.module, import.name);
    }
    assert_eq!(module.imports.iter().count(), 0);
    for (_, function) in module.funcs.iter_local_mut() {
        walrus::ir::dfs_pre_order_mut(&mut NoFloatMath, function, function.entry_block());
    }
    module.emit_wasm_file(path).unwrap();
}

// The upstream engine links generic arithmetic helpers. This language
// excludes their floating-point operations, including NaN-producing paths.
struct NoFloatMath;
impl walrus::ir::VisitorMut for NoFloatMath {
    fn visit_instr_mut(&mut self, op: &mut walrus::ir::Instr, _: &mut walrus::ir::InstrLocId) {
        use walrus::ir::{BinaryOp::*, Instr, UnaryOp::*, Unreachable};
        let forbidden = match op {
            Instr::Binop(b) => matches!(
                b.op,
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
            ),
            Instr::Unop(u) => matches!(
                u.op,
                F32Ceil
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
            ),
            _ => false,
        };
        if forbidden {
            *op = Instr::Unreachable(Unreachable {});
        }
    }
}
