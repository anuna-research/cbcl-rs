#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    alg: String,
    typ: String,
    kid: String,
}

// Decode a closed schema (including rejection of duplicate members) and
// verify the original signing input. Never use a token-selected algorithm,
// dereference a key URL or accept unsigned JSON.
fn signed<T: DeserializeOwned>(token: &str, typ: &str) -> Option<(T, String)> {
    if token.len() > 32768 {
        return None;
    }
    let (input, sig) = token.rsplit_once('.')?;
    let (header, payload) = input.split_once('.')?;
    let bytes = B64.decode(header).ok()?;
    if bytes.first() != Some(&b'{') {
        return None;
    }
    let header: Header = serde_json::from_slice(&bytes).ok()?;
    if header.alg != "EdDSA" || header.typ != typ {
        return None;
    }
    let (did, fragment) = header.kid.split_once('#')?;
    let key = did.strip_prefix("did:key:")?;
    if key != fragment {
        return None;
    }
    let public = Multikey::parse(key).ok()?;
    if public.codec() != PublicKeyCodec::Ed25519 || public.to_multibase() != key {
        return None;
    }
    let verifier = VerifyingKey::from_bytes(public.public_key_bytes().try_into().ok()?).ok()?;
    let signature = Signature::from_slice(&B64.decode(sig).ok()?).ok()?;
    verifier.verify_strict(input.as_bytes(), &signature).ok()?;
    let json = B64.decode(payload).ok()?;
    if json.first() != Some(&b'{') {
        return None;
    }
    Some((serde_json::from_slice(&json).ok()?, did.to_owned()))
}
