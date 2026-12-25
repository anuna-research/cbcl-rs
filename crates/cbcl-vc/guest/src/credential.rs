// Each profile defines its own closed Subject schema.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Extension {
    #[serde(rename = "@vocab")]
    vocab: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Credential {
    #[serde(rename = "@context")]
    context: (String, Extension),
    #[serde(rename = "type")]
    types: [String; 2],
    issuer: String,
    valid_from: String,
    valid_until: String,
    credential_subject: Subject,
}

fn policy<'a>(issuer: &'a SExpr, at: &SExpr) -> Option<(&'a str, DateTime<chrono::FixedOffset>)> {
    let (SExpr::List(issuer), SExpr::List(at)) = (issuer, at) else { return None };
    let [who, SExpr::Atom(Atom::Str(did))] = issuer.as_slice() else { return None };
    let [when, SExpr::Atom(Atom::Str(date))] = at.as_slice() else { return None };
    if !who.is_symbol("issuer") || !when.is_symbol("at") { return None }
    Some((did, DateTime::parse_from_rfc3339(date).ok()?))
}
