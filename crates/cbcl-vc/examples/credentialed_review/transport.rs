use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    admission::AdmissionGate,
    canonical::canonical_encode,
    dialect::Dialect,
    message::{Message, WrapperType},
    multikey::{Multikey, PublicKeyCodec},
    sexpr::SExpr,
    state::wire_address,
    store::ContentHash,
    witness::signer,
};
use ed25519_dalek::{Signature, VerifyingKey};

// A two-message transport with detached Ed25519 signatures. Each actor name
// encodes its public key, so a signature for one name cannot authenticate another.
pub struct Transport<'a> {
    pub dialect: &'a Dialect,
    pub editor: &'a str,
    pub root_signature: &'a str,
    pub review_signature: &'a str,
}

impl AdmissionGate for Transport<'_> {
    fn authenticate(&self, msg: &Message) -> Result<ContentHash, String> {
        let actor = signer(self.dialect, msg).ok_or("missing signed actor")?;
        let signature = if msg.wrapper_type() == Some(WrapperType::WithRoles) {
            if actor != self.editor {
                return Err("untrusted nomination".into());
            }
            self.root_signature
        } else {
            self.review_signature
        };
        let key = Multikey::parse(actor.strip_prefix('@').ok_or("expected @key")?)
            .map_err(|e| e.to_string())?;
        if key.codec() != PublicKeyCodec::Ed25519 {
            return Err("expected Ed25519".into());
        }
        let bytes = B64.decode(signature).map_err(|e| e.to_string())?;
        let sig = Signature::from_slice(&bytes).map_err(|e| e.to_string())?;
        VerifyingKey::from_bytes(
            key.public_key_bytes()
                .try_into()
                .map_err(|_| "key length")?,
        )
        .and_then(|vk| vk.verify_strict(&canonical_encode(&SExpr::from(msg)), &sig))
        .map_err(|e| e.to_string())?;
        Ok(ContentHash(wire_address(msg)))
    }
}
