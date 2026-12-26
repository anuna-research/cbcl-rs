//! Inspect the pinned cast policy without an authenticated nomination.
use cbcl_parser::{parse, parse_and_install_dialect};
use cbcl_vc::{Researcher, PROFILE};
use cbcl_witness_wasm::InspectionError;

fn main() -> Result<(), String> {
    let form = std::env::args()
        .nth(1)
        .unwrap_or_else(|| format!("(lang {PROFILE} (describe))"));
    let source = parse(include_str!("peer-review.cbcl")).map_err(|e| e.to_string())?;
    let registry = parse_and_install_dialect(&source).map_err(|e| e.to_string())?;
    let d = registry.get(1).ok_or("expected a peer-review dialect")?;
    let expr = parse(&form).map_err(|e| e.to_string())?;
    let result = Researcher::module(PROFILE)
        .ok_or("missing cast verifier")?
        .inspect(d, None, &expr)
        .map_err(|e| match e {
            InspectionError::Diagnostic(message) => message,
            _ => format!("{e:?}"),
        })?;
    println!("{result}");
    Ok(())
}
