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
