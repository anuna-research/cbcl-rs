//! Read-only Spindle queries against a pinned witness declaration.
use cbcl_parser::{parse, parse_and_install_dialect};
use cbcl_witness_wasm::InspectionError;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let form = args
        .next()
        .unwrap_or_else(|| "(lang spindle (describe))".into());
    let target = args.next().unwrap_or_else(|| "mint".into());
    let source = match args.next() {
        Some(path) => std::fs::read_to_string(path).map_err(|e| e.to_string())?,
        None => include_str!("treasury.cbcl").into(),
    };
    let registry = parse_and_install_dialect(&parse(&source).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let dialect = registry.get(1).ok_or("expected a dialect")?;
    let target = (target != "cast").then_some(target.as_str());
    let expression = parse(&form).map_err(|e| e.to_string())?;
    let result = cbcl_spindle::module()
        .inspect(dialect, target, &expression)
        .map_err(|e| match e {
            InspectionError::Diagnostic(message) => message,
            _ => format!("{e:?}"),
        })?;
    println!("{result}");
    Ok(())
}
