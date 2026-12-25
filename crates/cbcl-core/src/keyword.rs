//! Shared classification of unprefixed CBCL keyword names. Only classify
//! keys in their syntactic position. A keyword value or a nested list is data.
//! Options such as :pin and :fuel belong to the form that introduces them.

pub const THREAD: &str = "thread";
pub const SENDER: &str = "sender";
pub const CAUSED_BY: &str = "caused-by";
pub const SIGNER: &str = "signer";
pub const WITNESS: &str = "witness";
pub const REPLACES: &str = "replaces";
pub const ESCROW_PREV: &str = "escrow-prev";
pub const ESCROW_DEPS: &str = "escrow-deps";
pub const ESCROW_NONCE: &str = "escrow-nonce";

pub const ROUTING_KEYWORDS: &[&str] = &[CAUSED_BY, THREAD, "from", "to", SENDER];
pub const BOOKKEEPING_KEYWORDS: &[&str] = &[REPLACES, ESCROW_PREV, ESCROW_DEPS, ESCROW_NONCE];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    Routing,
    /// Only the authenticated envelope can supply this identity.
    Signer,
    Evidence,
    Bookkeeping,
    Application,
    Invalid,
}

pub fn classify(name: &str) -> Class {
    match name {
        "" => Class::Invalid,
        SIGNER => Class::Signer,
        WITNESS => Class::Evidence,
        _ if is_routing(name) => Class::Routing,
        _ if BOOKKEEPING_KEYWORDS.contains(&name) => Class::Bookkeeping,
        _ => Class::Application,
    }
}

/// Closed state messages can also carry routing metadata.
pub fn is_routing(name: &str) -> bool {
    ROUTING_KEYWORDS.contains(&name)
}

/// These routing fields have dedicated slots in Message::Simple.
pub fn is_lifted(name: &str) -> bool {
    matches!(name, THREAD | SENDER | CAUSED_BY)
}

/// Witnesses may only read application data, even in unselected branches.
pub fn application_field(name: &str) -> bool {
    classify(name) == Class::Application
}

/// Ordinary dialects can still use :witness as their own data field.
pub fn author_field(name: &str, guarded: bool) -> bool {
    match classify(name) {
        Class::Application => true,
        Class::Evidence => !guarded,
        _ => false,
    }
}
