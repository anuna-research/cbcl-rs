//! RFC 9804 canonical S-expression encoding for CBCL R4 signing.
//!
//! This module implements the canonical form defined in RFC 9804 §6.2 for use
//! in dialect signature creation and verification. It is separate from the
//! human-readable serializer in `serializer.rs`.
//!
//! # Canonical Form (RFC 9804 §6.2)
//!
//! - **Atoms** are encoded as length-prefixed octet strings: `<decimal-length>:<octets>`
//!   where the length has no leading zeros.
//! - **Lists** are encoded as `(` followed by concatenated encoded children
//!   followed by `)`, with no whitespace.
//! - Empty list is `()`.
//!
//! # CBCL Atom-to-Octet-String Mapping
//!
//! CBCL has typed atoms (Symbol, Keyword, Num, Float, Decimal, Bool, Str) while SPKI
//! S-expressions are fundamentally octet-strings plus lists. This module
//! defines a stable, injective mapping from CBCL atoms to octet strings
//! that becomes part of the protocol:
//!
//! | Variant        | Tag  | Octet-string encoding                 |
//! |----------------|------|---------------------------------------|
//! | `Symbol(s)`    | `S`  | `b"S"` ++ UTF-8 bytes of `s`          |
//! | `Keyword(k)`   | `K`  | `b"K"` ++ UTF-8 bytes of `k`          |
//! | `Str(s)`       | `Q`  | `b"Q"` ++ UTF-8 bytes of `s`          |
//! | `Num(n)`       | `N`  | `b"N"` ++ ASCII decimal of `n`        |
//! | `Float(f)`     | `F`  | `b"F"` ++ canonical finite float text     |
//! | `Decimal(d)`   | `D`  | `b"D"` ++ normalized text without `m`     |
//! | `Bool(true)`   | `B`  | `b"Bt"`                                |
//! | `Bool(false)`  | `B`  | `b"Bf"`                                |
//!
//! **Injectivity**: Each variant uses a distinct single-byte type tag prefix
//! (`S`, `K`, `Q`, `N`, `F`, `D`, `B`), guaranteeing that no value of one variant can
//! collide with a value of a different variant.
//!
//! The mapping is stable and MUST NOT change once published. It is a
//! protocol-level contract referenced by RFC 9804 §10.

#![forbid(unsafe_code)]

use crate::dialect::Dialect;
use crate::protocol::{CausalProtocol, NodeRef, StepDecl};
use crate::role::{RoleAnnotation, RoleCardinality, RoleDecl};
use crate::sexpr::{Atom, SExpr};
use crate::shape::{ShapeConstraint, ShapeRule, TypeConstraint};
use alloc::string::String;
use alloc::vec::Vec;

/// Version of the canonical signing form encoded in this module.
///
/// Bump this when the encoding produced by [`to_signable_sexpr`] changes
/// for any input dialect. Existing signatures are produced over a specific
/// version's bytes; a bump means a re-sign is required for verifying
/// implementations to interop. The version is informational — it is not
/// itself part of the signed body; v6 additionally signs the type profile. Mismatched versions across CBCL
/// implementations should fail loudly at integration time.
///
/// History:
/// - `1` (initial): name, extends, author, performatives, resources,
///   examples.
/// - `2`: adds `(causal-protocol …)` and `(shapes …)`
///   segments, gated on presence so dialects that omit both fields
///   produce v1-identical bytes (legacy signatures keep verifying).
/// - `3`: adds the `(roles …)` segment and a per-performative
///   `(role …)` element (SPEC-014 REQ-624), both gated on presence, so
///   role-free dialects produce v2-identical bytes and role annotations
///   cannot be stripped or rewritten in gossip without invalidating the
///   R4 signature.
/// - `4` (current): adds the `(causal-locality derive)` segment (SPEC-015
///   REQ-709), gated on the non-default mode, so `reject`-mode dialects
///   produce v3-identical bytes. Only the declared *mode* is signed — the
///   derived envelope-routing table is install-derived, deterministic from
///   the signed body, and therefore excluded like `hash` itself. Binding
///   the mode is load-bearing: without it a relay could flip a signed
///   `reject` dialect to `derive`, silently enlarging delivery obligations
///   under an intact signature.
/// - `5`: adds the `(state …)` and `(state-bounds …)` segments
///   (SPEC-019 REQ-1903), gated on presence, so dialects without a state
///   layer produce v4-identical bytes. The fold is signature-bound: it
///   cannot be stripped or rewritten in gossip under an intact signature.
/// - `6` (SPEC-040): unconditionally binds the type-profile and sorted type
///   environment. Explicit signature/self-address reissue is required.
/// - `7` (SPEC-042): canonicalises sibling shape declarations recursively.
/// - `8`: removes the verification budget from the signed resources.
/// - `9`: appends witness declarations when present. Legacy dialects
///   retain identical bytes, including both spellings of the role clause.
pub const CANONICAL_FORM_VERSION: u32 = 9;

/// Canonical parameter representation at message construction/encoding boundaries.
/// Sort whole keyword/value pairs, retaining positional slots and opaque values.
/// No fields are dropped or merged. Message recognition rejects missing values
/// and duplicate keys before calling this representation function.
/// SPEC-042's `BoundaryCanonical.canonicalTokens` is the proved algorithm model;
/// the live `canonical::parameter_function_matches_formal_model` campaign checks
/// this function directly, including mixed positional slots and opaque values.
pub fn canonical_params(params: &[SExpr]) -> Vec<SExpr> {
    let mut pairs = Vec::new();
    let mut slots = Vec::new();
    let mut i = 0;
    while i < params.len() {
        if let SExpr::Atom(Atom::Keyword(key)) = &params[i] {
            if let Some(value) = params.get(i + 1) {
                slots.push(i);
                pairs.push((key, value));
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    pairs.sort_by(|a, b| a.0.cmp(b.0));
    let mut out = params.to_vec();
    for (slot, (key, value)) in slots.into_iter().zip(pairs) {
        out[slot] = SExpr::Atom(Atom::Keyword(key.clone()));
        out[slot + 1] = value.clone();
    }
    out
}

/// Normalise unordered shape declarations once at dialect creation. Signing and
/// hashing use the same projection for dialects built directly by Rust callers.
/// SPEC-042's `BoundaryShapeCanonical.complete` proves recursive fixed-point,
/// ordering and structural preservation; its native key adapter is checked by
/// `canonical::dialect_function_matches_formal_model`.
pub fn canonicalise_dialect(d: &mut Dialect) {
    canonicalise_shapes(&mut d.shapes);
}

fn canonicalise_shapes(shapes: &mut [ShapeConstraint]) {
    fn normalise(rules: &mut [ShapeRule]) {
        for rule in rules.iter_mut() {
            if let ShapeRule::Require { children, .. } | ShapeRule::Optional { children, .. } = rule
            {
                normalise(children);
            }
        }
        rules.sort_by_cached_key(|r| {
            let (kind, key) = match r {
                ShapeRule::Require { keyword, .. } | ShapeRule::Optional { keyword, .. } => {
                    (0, keyword.as_str())
                }
                ShapeRule::MaxDepth(_) => (1, ""),
            };
            (
                kind,
                String::from(key),
                canonical_encode(&shape_rule_to_sexpr(r)),
            )
        });
    }
    for shape in shapes.iter_mut() {
        normalise(&mut shape.rules);
    }
    shapes.sort_by_cached_key(|s| (s.performative.clone(), canonical_encode(&shape_to_sexpr(s))));
}

// ---------------------------------------------------------------------------
// Atom-to-octet-string mapping
// ---------------------------------------------------------------------------

/// Map a CBCL atom to its canonical octet string representation.
///
/// This mapping is injective: distinct atoms always produce distinct byte sequences.
/// Each variant is prefixed with a unique type tag byte to guarantee injectivity:
///
/// | Variant        | Tag  | Encoding                        |
/// |----------------|------|---------------------------------|
/// | `Symbol(s)`    | `S`  | `b"S"` ++ UTF-8 bytes of `s`   |
/// | `Keyword(k)`   | `K`  | `b"K"` ++ UTF-8 bytes of `k`   |
/// | `Str(s)`       | `Q`  | `b"Q"` ++ UTF-8 bytes of `s`   |
/// | `Num(n)`       | `N`  | `b"N"` ++ ASCII decimal of `n`  |
/// | `Float(f)`     | `F`  | `b"F"` ++ canonical finite float text     |
/// | `Decimal(d)`   | `D`  | `b"D"` ++ normalized text without `m`     |
/// | `Bool(true)`   | `B`  | `b"Bt"`                         |
/// | `Bool(false)`  | `B`  | `b"Bf"`                         |
///
/// The tag bytes are chosen to be distinct ASCII uppercase letters.
/// Distinct type tags prevent collisions between different atom variants.
pub fn atom_to_octets(atom: &Atom) -> Vec<u8> {
    match atom {
        Atom::Symbol(s) => {
            let mut v = Vec::with_capacity(1 + s.len());
            v.push(b'S');
            v.extend_from_slice(s.as_bytes());
            v
        }
        Atom::Keyword(k) => {
            let mut v = Vec::with_capacity(1 + k.len());
            v.push(b'K');
            v.extend_from_slice(k.as_bytes());
            v
        }
        Atom::Str(s) => {
            let mut v = Vec::with_capacity(1 + s.len());
            v.push(b'Q');
            v.extend_from_slice(s.as_bytes());
            v
        }
        Atom::Float(n) => alloc::format!("F{n}").into_bytes(),
        Atom::Decimal(n) => alloc::format!("D{}", n.as_str()).into_bytes(),
        Atom::Num(n) => {
            use alloc::format;
            let s = format!("{n}");
            let mut v = Vec::with_capacity(1 + s.len());
            v.push(b'N');
            v.extend_from_slice(s.as_bytes());
            v
        }
        Atom::Bool(b) => {
            if *b {
                Vec::from(b"Bt".as_slice())
            } else {
                Vec::from(b"Bf".as_slice())
            }
        }
    }
}

// ---------------------------------------------------------------------------
// RFC 9804 canonical encoder
// ---------------------------------------------------------------------------

/// Encode an S-expression in RFC 9804 canonical form.
///
/// - Atoms: map to octet string via [`atom_to_octets`], then emit `<len>:<octets>`.
/// - Lists: `(` ++ encode(child₁) ++ encode(child₂) ++ … ++ `)` (no whitespace).
///
/// The output is deterministic: `canonical_encode(e1) == canonical_encode(e2)` iff `e1 == e2`.
pub fn canonical_encode(sexpr: &SExpr) -> Vec<u8> {
    let mut buf = Vec::new();
    encode_to(sexpr, &mut |bytes| buf.extend_from_slice(bytes));
    buf
}

/// Emit the canonical bytes to an infallible sink without intermediate buffers.
/// Buffered encoding and streamed hashing share this exact representation.
pub(crate) fn encode_to(sexpr: &SExpr, sink: &mut impl FnMut(&[u8])) {
    match sexpr {
        SExpr::Atom(atom) => match atom {
            Atom::Symbol(s) => encode_symbol_to(s, sink),
            Atom::Keyword(s) => encode_tagged_to(b'K', s.as_bytes(), sink),
            Atom::Str(s) => encode_tagged_to(b'Q', s.as_bytes(), sink),
            Atom::Bool(b) => encode_tagged_to(b'B', if *b { b"t" } else { b"f" }, sink),
            Atom::Float(n) => encode_tagged_to(b'F', alloc::format!("{n}").as_bytes(), sink),
            Atom::Decimal(n) => encode_tagged_to(b'D', n.as_str().as_bytes(), sink),
            Atom::Num(n) => {
                // unsigned_abs also handles i64::MIN without overflow.
                let mut digits = [0u8; 21];
                let mut offset = digits.len();
                let mut magnitude = n.unsigned_abs();
                loop {
                    offset -= 1;
                    digits[offset] = b'0' + (magnitude % 10) as u8;
                    magnitude /= 10;
                    if magnitude == 0 {
                        break;
                    }
                }
                if *n < 0 {
                    offset -= 1;
                    digits[offset] = b'-';
                }
                encode_tagged_to(b'N', &digits[offset..], sink);
            }
        },
        SExpr::List(items) => {
            sink(b"(");
            for item in items {
                encode_to(item, sink);
            }
            sink(b")");
        }
    }
}

/// Encode a borrowed symbol, including its type tag and octet length.
pub(crate) fn encode_symbol_to(symbol: &str, sink: &mut impl FnMut(&[u8])) {
    encode_tagged_to(b'S', symbol.as_bytes(), sink);
}

fn encode_tagged_to(tag: u8, octets: &[u8], sink: &mut impl FnMut(&[u8])) {
    let mut digits = [0u8; usize::BITS as usize];
    let mut offset = digits.len();
    let mut length = octets.len() + 1;
    loop {
        offset -= 1;
        digits[offset] = b'0' + (length % 10) as u8;
        length /= 10;
        if length == 0 {
            break;
        }
    }
    sink(&digits[offset..]);
    sink(b":");
    sink(&[tag]);
    sink(octets);
}

// Independent pre-streaming encoder retained only as a compatibility oracle.
#[cfg(test)]
pub(crate) fn reference_encode(sexpr: &SExpr) -> Vec<u8> {
    fn append(sexpr: &SExpr, buf: &mut Vec<u8>) {
        match sexpr {
            SExpr::Atom(atom) => {
                let octets = atom_to_octets(atom);
                buf.extend_from_slice(alloc::format!("{}:", octets.len()).as_bytes());
                buf.extend_from_slice(&octets);
            }
            SExpr::List(items) => {
                buf.push(b'(');
                for item in items {
                    append(item, buf);
                }
                buf.push(b')');
            }
        }
    }
    let mut buf = Vec::new();
    append(sexpr, &mut buf);
    buf
}

// ---------------------------------------------------------------------------
// Signable S-expression builder
// ---------------------------------------------------------------------------

/// Build the canonical S-expression for signing a dialect.
///
/// Includes every semantics-relevant field, excludes integrity fields
/// (signature, hash, protocol). The structure is:
///
/// ```text
/// (dialect <name>
///   (type-profile "cbcl-flat-v1-unicode16")
///   (types (<name> <expression>)*)
///   (extends <parent>*)
///   (author <author>?)
///   (performatives (perf <name> (params <p>*) <template>)*)
///   (resources <max-depth> <max-expansion-size>)
///   (examples <example>*)
///   (causal-protocol <step>+)?      ; only when d.causal_protocol is Some
///   (shapes <shape>+)?              ; only when d.shapes is non-empty
/// ```
///
/// Performative order is preserved — different orderings produce different
/// signable S-expressions (r4-002).
///
/// `causal_protocol` and `shapes` are *only* appended when present so a
/// dialect that omits them produces the same canonical bytes as before
/// these fields existed — existing signatures over such dialects keep
/// verifying through v5. Version 6 deliberately requires reissue for every dialect.
/// Dialects that *do* declare a protocol or shapes get those
/// fields fully bound by the signature.
pub fn to_signable_sexpr(d: &Dialect) -> SExpr {
    use alloc::vec;

    let mut top = vec![
        SExpr::Atom(Atom::Symbol(String::from("dialect"))),
        SExpr::Atom(Atom::Str(d.name.clone())),
    ];

    top.push(SExpr::List(vec![
        SExpr::Atom(Atom::Symbol("type-profile".into())),
        SExpr::Atom(Atom::Str(crate::contracts::PROFILE.into())),
    ]));
    let mut types = vec![SExpr::Atom(Atom::Symbol("types".into()))];
    for (name, expression) in &d.types {
        types.push(SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(name.clone())),
            expression.clone(),
        ]));
    }
    top.push(SExpr::List(types));

    // extends
    let mut extends_list = vec![SExpr::Atom(Atom::Symbol(String::from("extends")))];
    for e in &d.extends {
        extends_list.push(SExpr::Atom(Atom::Str(e.clone())));
    }
    top.push(SExpr::List(extends_list));

    // author
    let mut author_list = vec![SExpr::Atom(Atom::Symbol(String::from("author")))];
    if let Some(ref a) = d.author {
        author_list.push(SExpr::Atom(Atom::Str(a.clone())));
    }
    top.push(SExpr::List(author_list));

    // performatives
    let mut perfs = vec![SExpr::Atom(Atom::Symbol(String::from("performatives")))];
    for p in &d.performatives {
        let mut params_list = vec![SExpr::Atom(Atom::Symbol(String::from("params")))];
        params_list.extend(p.params.clone());

        let mut perf_items = vec![
            SExpr::Atom(Atom::Symbol(String::from("perf"))),
            SExpr::Atom(Atom::Str(p.name.clone())),
            SExpr::List(params_list),
            p.template.clone(),
        ];
        // role annotation (SPEC-014 REQ-624) — only when present
        // (backward-compat: unannotated performatives keep v2 bytes).
        if let Some(ref ann) = p.role {
            perf_items.push(role_annotation_to_sexpr(ann));
        }
        perfs.push(SExpr::List(perf_items));
    }
    top.push(SExpr::List(perfs));

    // resources
    top.push(SExpr::List(vec![
        SExpr::Atom(Atom::Symbol(String::from("resources"))),
        SExpr::Atom(Atom::Num(d.resources.max_depth as i64)),
        SExpr::Atom(Atom::Num(d.resources.max_expansion_size as i64)),
    ]));

    // examples
    let mut examples_list = vec![SExpr::Atom(Atom::Symbol(String::from("examples")))];
    examples_list.extend(d.examples.clone());
    top.push(SExpr::List(examples_list));

    // causal-protocol (REQ-200/201) — only when present (backward-compat).
    if let Some(ref proto) = d.causal_protocol {
        top.push(protocol_to_sexpr(proto));
    }

    // shapes (REQ-220) — only when non-empty (backward-compat).
    if !d.shapes.is_empty() {
        top.push(shapes_to_sexpr(&d.shapes));
    }

    // roles (SPEC-014 REQ-624) — only when non-empty (backward-compat).
    if !d.roles.is_empty() {
        top.push(roles_to_sexpr(&d.roles));
    }

    // causal-locality mode (SPEC-015 REQ-709) — only under the non-default
    // `derive` (backward-compat: reject-mode dialects keep v3 bytes). The
    // derived routing table is deliberately excluded: it is a deterministic
    // function of the signed body, recomputed at install, so signing the
    // mode alone binds the semantics without freezing the derivation.
    if matches!(d.causal_locality, crate::role::CausalLocality::Derive(_)) {
        top.push(SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("causal-locality"))),
            SExpr::Atom(Atom::Symbol(String::from("derive"))),
        ]));
    }

    // state (SPEC-019 REQ-1903) — only when present (backward-compat).
    if let Some(ref clause) = d.state {
        top.push(state_to_sexpr(clause));
    }
    if let Some(ref b) = d.state_bounds {
        top.push(SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("state-bounds"))),
            SExpr::Atom(Atom::Num(b.max_string as i64)),
            SExpr::Atom(Atom::Num(b.max_list as i64)),
            SExpr::Atom(Atom::Num(b.max_number)),
            SExpr::Atom(Atom::Num(b.max_fields as i64)),
        ]));
    }

    if !d.threads.is_empty() {
        top.push(crate::threads::declaration(&d.threads));
    }
    if !d.witnesses.is_empty() {
        let mut clauses = vec![SExpr::Atom(Atom::Symbol(String::from("witness-v1")))];
        clauses.extend_from_slice(&d.witnesses);
        top.push(SExpr::List(clauses));
    }
    SExpr::List(top)
}

/// Encode the state clause deterministically, in clause order (order is
/// part of the signed body: later fields may reference earlier ones).
fn state_to_sexpr(clause: &crate::state::StateClause) -> SExpr {
    use crate::state::{Entry, Rule};
    use alloc::vec;
    let s = |x: &str| SExpr::Atom(Atom::Str(String::from(x)));
    let sym = |x: &str| SExpr::Atom(Atom::Symbol(String::from(x)));
    let mut items = vec![sym("state")];
    for e in &clause.entries {
        match e {
            Entry::Lattice(definition) => items.push(definition.to_sexpr()),
            Entry::Freeze {
                field,
                verb,
                policy,
            } => {
                items.push(SExpr::List(vec![
                    sym("freeze"),
                    s(field),
                    s(verb),
                    sym(policy.as_str()),
                ]));
            }
            Entry::Domain { verb, key, field } => {
                items.push(SExpr::List(vec![sym("domain"), s(verb), s(key), s(field)]));
            }
            Entry::Condition { name, condition } => {
                items.push(SExpr::List(vec![
                    sym("threshold"),
                    s(name),
                    condition.to_sexpr(),
                ]));
            }
            Entry::Threshold {
                name,
                field,
                elements,
            } => {
                let mut t = vec![sym("threshold"), s(name), s(field)];
                t.extend(elements.iter().map(|e| e.to_sexpr()));
                items.push(SExpr::List(t));
            }
            Entry::Field { name, rule } => {
                let mut r = vec![sym(rule.head())];
                match rule {
                    Rule::Context { path, .. } => r.extend(path.iter().map(|p| s(p))),
                    Rule::Lift(lift) => r.extend(lift.arguments()),
                    Rule::BoundedCounter(c) => r.extend(c.canonical_options()),
                    Rule::LwwRegister { verb, key, clock }
                    | Rule::LwwPerSigner { verb, key, clock } => {
                        r.extend([s(verb), s(key), s(clock)]);
                    }
                    Rule::LwwMap {
                        verb,
                        key,
                        value,
                        clock,
                        delete,
                    } => {
                        r.extend([s(verb), s(key), s(value), s(clock)]);
                        if let Some(d) = delete {
                            r.push(s(d));
                        }
                    }
                    Rule::Initial { verb, key }
                    | Rule::Events { verb, key }
                    | Rule::SetUnion { verb, key }
                    | Rule::Values { verb, key } => {
                        r.push(s(verb));
                        r.push(s(key));
                    }

                    Rule::Exists { verb } | Rule::Count { verb } | Rule::Progress { verb } => {
                        r.push(s(verb))
                    }
                    Rule::ValuesPerKey {
                        verb,
                        key,
                        value,
                        delete,
                    } => {
                        r.push(s(verb));
                        r.push(s(key));
                        r.push(s(value));
                        if let Some(d) = delete {
                            r.push(s(d));
                        }
                    }
                    Rule::ObservedSet { add, remove, key } => {
                        r.push(s(add));
                        r.push(s(remove));
                        r.push(s(key));
                    }
                    Rule::Counter { inc, dec, key } => {
                        r.push(s(inc));
                        r.push(s(dec));
                        r.push(s(key));
                    }
                    Rule::Histogram { field } | Rule::Sum { field } => r.push(s(field)),
                }
                items.push(SExpr::List(vec![sym("field"), s(name), SExpr::List(r)]));
            }
        }
    }
    SExpr::List(items)
}

/// The hash of a dialect's *body*: its canonical form with the name slot
/// empty (SPEC-019 R.6, ADR-1903). Lowercase hex, no prefix. A name is a
/// pointer; the body hash never sees it.
pub fn dialect_body_hash(d: &Dialect) -> String {
    use sha2::{Digest, Sha256};
    let mut body = d.clone();
    body.name = String::new();
    let digest = Sha256::digest(dialect_canonical_bytes(&body));
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// The name a self-addressed dialect carries: `f1220` plus its body
/// hash (SPEC-019 REQ-1927), spelled like every other content address.
pub fn dialect_name(d: &Dialect) -> String {
    let mut out = String::from(crate::r7::SELF_ADDRESS_PREFIX);
    out.push_str(&dialect_body_hash(d));
    out
}

/// Encode the declared roles deterministically, preserving declaration
/// order (order is part of the signed body).
fn roles_to_sexpr(roles: &[RoleDecl]) -> SExpr {
    use alloc::vec;
    let mut items = vec![SExpr::Atom(Atom::Symbol(String::from("roles")))];
    for r in roles {
        let card = match r.cardinality {
            RoleCardinality::Singleton => "singleton",
            RoleCardinality::Indexed => "indexed",
        };
        items.push(SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("role-decl"))),
            SExpr::Atom(Atom::Str(r.name.clone())),
            SExpr::Atom(Atom::Symbol(String::from(card))),
        ]));
    }
    SExpr::List(items)
}

/// Encode a per-performative `:from`/`:to` annotation. The recipient set is
/// a `BTreeSet`, so iteration (and hence the signed byte order) is sorted.
fn role_annotation_to_sexpr(ann: &RoleAnnotation) -> SExpr {
    use alloc::vec;
    let mut to_items = vec![SExpr::Atom(Atom::Symbol(String::from("to")))];
    for r in &ann.to {
        to_items.push(SExpr::Atom(Atom::Str(r.clone())));
    }
    SExpr::List(vec![
        SExpr::Atom(Atom::Symbol(String::from("role"))),
        SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("from"))),
            SExpr::Atom(Atom::Str(ann.from.clone())),
        ]),
        SExpr::List(to_items),
    ])
}

/// Encode a `CausalProtocol` deterministically. Steps come from a `BTreeMap`
/// so iteration is sorted by performative name.
///
/// **Note on `Some(empty)` vs `None`.** A dialect with
/// `causal_protocol: Some(CausalProtocol { steps: BTreeMap::new() })`
/// emits `(causal-protocol)` here, while `None` emits nothing at all.
/// These two states are semantically equivalent ("no causal constraints")
/// but produce distinct canonical bytes. The encoding stays faithful to the
/// data structure; if a downstream "normalize Some(empty) → None" rewrite
/// is ever introduced, it would break signatures over dialects that the
/// parser had constructed in the `Some(empty)` shape, so the normalization
/// must happen *before* the dialect is signed.
fn protocol_to_sexpr(p: &CausalProtocol) -> SExpr {
    use alloc::vec;
    let mut items = vec![SExpr::Atom(Atom::Symbol(String::from("causal-protocol")))];
    for step in p.steps.values() {
        items.push(step_to_sexpr(step));
    }
    SExpr::List(items)
}

fn step_to_sexpr(s: &StepDecl) -> SExpr {
    use alloc::vec;
    let mut preds = vec![SExpr::Atom(Atom::Symbol(String::from("predecessors")))];
    for nr in &s.predecessors {
        preds.push(node_ref_to_sexpr(nr));
    }
    let mut succs = vec![SExpr::Atom(Atom::Symbol(String::from("successors")))];
    for nr in &s.successors {
        succs.push(node_ref_to_sexpr(nr));
    }
    SExpr::List(vec![
        SExpr::Atom(Atom::Symbol(String::from("step"))),
        SExpr::Atom(Atom::Str(s.performative.clone())),
        SExpr::List(preds),
        SExpr::List(succs),
    ])
}

fn node_ref_to_sexpr(nr: &NodeRef) -> SExpr {
    use alloc::vec;
    match nr {
        NodeRef::Single(s) => SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("single"))),
            SExpr::Atom(Atom::Str(s.clone())),
        ]),
        NodeRef::Any(set) => {
            let mut v = vec![SExpr::Atom(Atom::Symbol(String::from("any")))];
            for s in set {
                v.push(SExpr::Atom(Atom::Str(s.clone())));
            }
            SExpr::List(v)
        }
        NodeRef::All(set) => {
            let mut v = vec![SExpr::Atom(Atom::Symbol(String::from("all")))];
            for s in set {
                v.push(SExpr::Atom(Atom::Str(s.clone())));
            }
            SExpr::List(v)
        }
    }
}

/// Encode unordered shape conjunctions in the creation boundary's order.
fn shapes_to_sexpr(shapes: &[ShapeConstraint]) -> SExpr {
    use alloc::vec;
    let mut items = vec![SExpr::Atom(Atom::Symbol(String::from("shapes")))];
    // Use the creation projection for direct Rust construction as well.
    let mut canonical = shapes.to_vec();
    canonicalise_shapes(&mut canonical);
    for s in &canonical {
        items.push(shape_to_sexpr(s));
    }
    SExpr::List(items)
}

fn shape_to_sexpr(s: &ShapeConstraint) -> SExpr {
    use alloc::vec;
    let mut v = vec![
        SExpr::Atom(Atom::Symbol(String::from("shape"))),
        SExpr::Atom(Atom::Str(s.performative.clone())),
    ];
    for r in &s.rules {
        v.push(shape_rule_to_sexpr(r));
    }
    SExpr::List(v)
}

fn shape_rule_to_sexpr(r: &ShapeRule) -> SExpr {
    use alloc::vec;
    match r {
        ShapeRule::Require {
            keyword,
            type_constraint,
            children,
        } => {
            let mut v = vec![
                SExpr::Atom(Atom::Symbol(String::from("require"))),
                SExpr::Atom(Atom::Str(keyword.clone())),
                type_constraint_to_sexpr(type_constraint),
            ];
            for c in children {
                v.push(shape_rule_to_sexpr(c));
            }
            SExpr::List(v)
        }
        ShapeRule::Optional {
            keyword,
            type_constraint,
            default,
            children,
        } => {
            let mut v = vec![
                SExpr::Atom(Atom::Symbol(String::from("optional"))),
                SExpr::Atom(Atom::Str(keyword.clone())),
                type_constraint_to_sexpr(type_constraint),
                default_to_sexpr(default),
            ];
            for c in children {
                v.push(shape_rule_to_sexpr(c));
            }
            SExpr::List(v)
        }
        ShapeRule::MaxDepth(n) => SExpr::List(vec![
            SExpr::Atom(Atom::Symbol(String::from("max-depth"))),
            SExpr::Atom(Atom::Num(*n as i64)),
        ]),
    }
}

fn type_constraint_to_sexpr(tc: &Option<TypeConstraint>) -> SExpr {
    use alloc::vec;
    let mut v = vec![SExpr::Atom(Atom::Symbol(String::from("type")))];
    if let Some(t) = tc {
        let name = match t {
            TypeConstraint::String => "string",
            TypeConstraint::AgentKey => "agent-key",
            TypeConstraint::Hlc => "hlc",
            TypeConstraint::Float => "float",
            TypeConstraint::Decimal => "decimal",
            TypeConstraint::Integer => "integer",
            TypeConstraint::Contract(c) => {
                v.push(c.source().clone());
                return SExpr::List(v);
            }
            TypeConstraint::Number => "number",
            TypeConstraint::Nonnegative => "nonnegative",
            TypeConstraint::Bool => "bool",
            TypeConstraint::Symbol => "symbol",
            TypeConstraint::Keyword => "keyword",
            TypeConstraint::List => "list",
        };
        v.push(SExpr::Atom(Atom::Symbol(String::from(name))));
    }
    SExpr::List(v)
}

fn default_to_sexpr(d: &Option<SExpr>) -> SExpr {
    use alloc::vec;
    let mut v = vec![SExpr::Atom(Atom::Symbol(String::from("default")))];
    if let Some(e) = d {
        v.push(e.clone());
    }
    SExpr::List(v)
}

/// Compute the canonical bytes for signing a dialect.
///
/// This is the composition: `canonical_encode(to_signable_sexpr(d))`.
/// These bytes are the sole input to both `Signer::sign` and hash computation.
pub fn dialect_canonical_bytes(d: &Dialect) -> Vec<u8> {
    canonical_encode(&to_signable_sexpr(d))
}

/// Compute a dialect's canonical content hash: `f1220<lowercase-hex64>`
/// over [`dialect_canonical_bytes`] (SPEC-014 REQ-628).
///
/// This follows the same discipline as message content hashing (SPEC-003
/// REQ-314): the hash input is the RFC 9804 canonical serialization, never
/// the human-readable form, so whitespace/formatting differences in dialect
/// source cannot change the hash while any semantic change does. Integrity
/// fields (`signature`, `hash`, `protocol`) are excluded from the signable
/// form, so populating `Dialect::hash` with this value does not perturb it.
pub fn dialect_hash(d: &Dialect) -> String {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(dialect_canonical_bytes(d));
    crate::multihash::encode(&digest.into())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dialect::{base_dialect, PerformativeDef, ResourceBounds};
    use alloc::string::String;
    use alloc::vec;

    #[test]
    fn canonical_stream_preserves_decimal_and_utf8_boundaries() {
        let mut values = vec![SExpr::List(vec![])];
        for n in [i64::MIN, -1_000_000, -10, -1, 0, 1, 9, 10, i64::MAX] {
            values.push(SExpr::Atom(Atom::Num(n)));
        }
        for value in [true, false] {
            values.push(SExpr::Atom(Atom::Bool(value)));
        }
        for length in [0, 1, 8, 9, 10, 98, 99, 100, 998, 999, 1000] {
            for unit in ["x", "é", "🙂"] {
                let value = unit.repeat(length);
                values.extend([
                    SExpr::Atom(Atom::Symbol(value.clone())),
                    SExpr::Atom(Atom::Keyword(value.clone())),
                    SExpr::Atom(Atom::Str(value)),
                ]);
            }
        }
        values.extend([
            SExpr::Atom(Atom::Str("\0\n\r\t():\\\"".into())),
            SExpr::Atom(Atom::Symbol("\0():\n".into())),
            SExpr::Atom(Atom::Keyword("é\r\t".into())),
        ]);
        for value in &values {
            assert_eq!(canonical_encode(value), reference_encode(value));
        }
        let nested = SExpr::List(vec![SExpr::List(values.clone()), SExpr::List(values)]);
        assert_eq!(canonical_encode(&nested), reference_encode(&nested));
    }

    proptest::proptest! {
        #[test]
        fn canonical_stream_matches_reference_for_recursive_values(
            value in {
                use proptest::prelude::*;
                prop_oneof![
                    any::<i64>().prop_map(|n| SExpr::Atom(Atom::Num(n))),
                    any::<bool>().prop_map(|b| SExpr::Atom(Atom::Bool(b))),
                    ".{0,64}".prop_map(|s| SExpr::Atom(Atom::Symbol(s))),
                    ".{0,64}".prop_map(|s| SExpr::Atom(Atom::Keyword(s))),
                    ".{0,64}".prop_map(|s| SExpr::Atom(Atom::Str(s))),
                ].prop_recursive(6, 128, 8, |inner| {
                    proptest::collection::vec(inner, 0..8).prop_map(SExpr::List)
                })
            }
        ) {
            use sha2::{Digest, Sha256};
            let expected = reference_encode(&value);
            proptest::prop_assert_eq!(canonical_encode(&value), expected.clone());
            let mut hasher = Sha256::new();
            encode_to(&value, &mut |bytes| hasher.update(bytes));
            proptest::prop_assert_eq!(hasher.finalize(), Sha256::digest(&expected));
        }
    }

    // ====================================================================
    // Phase 1: Atom-to-octet mapping tests
    // ====================================================================

    #[test]
    fn atom_octets_symbol() {
        assert_eq!(atom_to_octets(&Atom::Symbol("hello".into())), b"Shello");
    }

    #[test]
    fn atom_octets_symbol_empty() {
        assert_eq!(atom_to_octets(&Atom::Symbol(String::new())), b"S");
    }

    #[test]
    fn atom_octets_keyword() {
        assert_eq!(atom_to_octets(&Atom::Keyword("key".into())), b"Kkey");
    }

    #[test]
    fn atom_octets_keyword_with_hyphen() {
        assert_eq!(atom_to_octets(&Atom::Keyword("my-key".into())), b"Kmy-key");
    }

    #[test]
    fn atom_octets_string() {
        assert_eq!(atom_to_octets(&Atom::Str("hi".into())), b"Qhi");
    }

    #[test]
    fn atom_octets_string_empty() {
        assert_eq!(atom_to_octets(&Atom::Str(String::new())), b"Q");
    }

    #[test]
    fn atom_octets_num_positive() {
        assert_eq!(atom_to_octets(&Atom::Num(42)), b"N42");
    }

    #[test]
    fn atom_octets_num_negative() {
        assert_eq!(atom_to_octets(&Atom::Num(-7)), b"N-7");
    }

    #[test]
    fn atom_octets_num_zero() {
        assert_eq!(atom_to_octets(&Atom::Num(0)), b"N0");
    }

    #[test]
    fn atom_octets_num_max() {
        let mut expected = vec![b'N'];
        expected.extend_from_slice(alloc::format!("{}", i64::MAX).as_bytes());
        assert_eq!(atom_to_octets(&Atom::Num(i64::MAX)), expected);
    }

    #[test]
    fn atom_octets_num_min() {
        let mut expected = vec![b'N'];
        expected.extend_from_slice(alloc::format!("{}", i64::MIN).as_bytes());
        assert_eq!(atom_to_octets(&Atom::Num(i64::MIN)), expected);
    }

    #[test]
    fn atom_octets_bool_true() {
        assert_eq!(atom_to_octets(&Atom::Bool(true)), b"Bt");
    }

    #[test]
    fn atom_octets_bool_false() {
        assert_eq!(atom_to_octets(&Atom::Bool(false)), b"Bf");
    }

    #[test]
    fn atom_octets_unicode_symbol() {
        let s = "héllo";
        let mut expected = vec![b'S'];
        expected.extend_from_slice(s.as_bytes());
        assert_eq!(atom_to_octets(&Atom::Symbol(s.into())), expected);
    }

    #[test]
    fn atom_octets_unicode_string() {
        let s = "日本語";
        let mut expected = vec![b'Q'];
        expected.extend_from_slice(s.as_bytes());
        assert_eq!(atom_to_octets(&Atom::Str(s.into())), expected);
    }

    /// The mapping must be injective: distinct atoms produce distinct byte sequences.
    #[test]
    fn atom_mapping_injective() {
        let atoms = vec![
            Atom::Symbol("t".into()),
            Atom::Bool(true),
            Atom::Symbol("f".into()),
            Atom::Bool(false),
            Atom::Symbol("42".into()),
            Atom::Num(42),
            Atom::Symbol(":key".into()),
            Atom::Keyword("key".into()),
            Atom::Str("hello".into()),
            Atom::Symbol("\"hello".into()),
            Atom::Num(0),
            Atom::Symbol("0".into()),
            Atom::Num(-1),
            Atom::Symbol("-1".into()),
        ];
        let octets: Vec<Vec<u8>> = atoms.iter().map(atom_to_octets).collect();
        // Check each pair for uniqueness
        for i in 0..octets.len() {
            for j in (i + 1)..octets.len() {
                // Same octets implies same atom
                if octets[i] == octets[j] {
                    assert_eq!(
                        atoms[i], atoms[j],
                        "injectivity violation: {:?} and {:?} produce same octets {:?}",
                        atoms[i], atoms[j], octets[i]
                    );
                }
            }
        }
    }

    // ====================================================================
    // Phase 2: Canonical encoder tests
    // ====================================================================

    #[test]
    fn encode_symbol() {
        // Symbol "abc" -> octets "Sabc" (4 bytes) -> "4:Sabc"
        let e = SExpr::Atom(Atom::Symbol("abc".into()));
        assert_eq!(canonical_encode(&e), b"4:Sabc");
    }

    #[test]
    fn encode_empty_symbol() {
        // Symbol "" -> octets "S" (1 byte) -> "1:S"
        let e = SExpr::Atom(Atom::Symbol(String::new()));
        assert_eq!(canonical_encode(&e), b"1:S");
    }

    #[test]
    fn encode_num() {
        // Num(42) -> octets "N42" (3 bytes) -> "3:N42"
        let e = SExpr::Atom(Atom::Num(42));
        assert_eq!(canonical_encode(&e), b"3:N42");
    }

    #[test]
    fn encode_negative_num() {
        // Num(-7) -> octets "N-7" (3 bytes) -> "3:N-7"
        let e = SExpr::Atom(Atom::Num(-7));
        assert_eq!(canonical_encode(&e), b"3:N-7");
    }

    #[test]
    fn encode_bool_true() {
        // Bool(true) -> octets "Bt" (2 bytes) -> "2:Bt"
        let e = SExpr::Atom(Atom::Bool(true));
        assert_eq!(canonical_encode(&e), b"2:Bt");
    }

    #[test]
    fn encode_bool_false() {
        // Bool(false) -> octets "Bf" (2 bytes) -> "2:Bf"
        let e = SExpr::Atom(Atom::Bool(false));
        assert_eq!(canonical_encode(&e), b"2:Bf");
    }

    #[test]
    fn encode_keyword() {
        // Keyword "key" -> octets "Kkey" (4 bytes) -> "4:Kkey"
        let e = SExpr::Atom(Atom::Keyword("key".into()));
        assert_eq!(canonical_encode(&e), b"4:Kkey");
    }

    #[test]
    fn encode_string() {
        // Str "hi" -> octets "Qhi" (3 bytes) -> "3:Qhi"
        let e = SExpr::Atom(Atom::Str("hi".into()));
        assert_eq!(canonical_encode(&e), b"3:Qhi");
    }

    #[test]
    fn encode_empty_list() {
        let e = SExpr::List(vec![]);
        assert_eq!(canonical_encode(&e), b"()");
    }

    #[test]
    fn encode_simple_list() {
        // (tell "hi") -> (5:Stell3:Qhi)
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Symbol("tell".into())),
            SExpr::Atom(Atom::Str("hi".into())),
        ]);
        assert_eq!(canonical_encode(&e), b"(5:Stell3:Qhi)");
    }

    #[test]
    fn encode_nested_list() {
        // (x (1)) -> (2:Sx(3:N1))
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Symbol("x".into())),
            SExpr::List(vec![SExpr::Atom(Atom::Num(1))]),
        ]);
        assert_eq!(canonical_encode(&e), b"(2:Sx(2:N1))");
    }

    #[test]
    fn encode_deeply_nested() {
        // ((((a)))) -> ((((2:Sa))))
        let mut e = SExpr::Atom(Atom::Symbol("a".into()));
        for _ in 0..4 {
            e = SExpr::List(vec![e]);
        }
        assert_eq!(canonical_encode(&e), b"((((2:Sa))))");
    }

    #[test]
    fn encode_deterministic() {
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Symbol("hello".into())),
            SExpr::Atom(Atom::Num(42)),
            SExpr::Atom(Atom::Bool(true)),
        ]);
        let a = canonical_encode(&e);
        let b = canonical_encode(&e);
        assert_eq!(a, b);
    }

    #[test]
    fn encode_no_leading_zeros_in_length() {
        // Symbol "abcdefghi" (9 chars) -> octets "Sabcdefghi" (10 bytes) -> "10:Sabcdefghi"
        let e = SExpr::Atom(Atom::Symbol("abcdefghi".into()));
        let encoded = canonical_encode(&e);
        assert_eq!(&encoded[..3], b"10:");
        assert_eq!(&encoded[3..], b"Sabcdefghi");
    }

    // ====================================================================
    // Phase 3: Signable S-expression builder tests
    // ====================================================================

    fn test_dialect(name: &str) -> Dialect {
        Dialect {
            types: Default::default(),
            roles: Vec::new(),
            state: None,
            threads: Default::default(),
            witnesses: Default::default(),
            state_bounds: None,
            causal_locality: Default::default(),
            name: String::from(name),
            extends: vec![],
            author: Some(String::from("@test")),
            performatives: vec![PerformativeDef {
                role: None,
                name: String::from("greet"),
                params: vec![],
                template: SExpr::List(vec![
                    SExpr::Atom(Atom::Symbol(String::from("effect"))),
                    SExpr::Atom(Atom::Symbol(String::from("greet-action"))),
                ]),
            }],
            resources: ResourceBounds {
                max_depth: 8,
                max_expansion_size: 512,
            },
            examples: vec![],
            signature: Some(vec![0xAA]),
            hash: Some(String::from("f1220abc")),
            protocol: Some(String::from("ed25519")),
            causal_protocol: None,
            shapes: Vec::new(),
        }
    }

    #[test]
    fn signable_excludes_integrity_fields() {
        let d = test_dialect("test");
        let sexpr = to_signable_sexpr(&d);
        let encoded = canonical_encode(&sexpr);
        let encoded_str = core::str::from_utf8(&encoded).unwrap();
        // Must not contain signature, hash, or protocol
        assert!(!encoded_str.contains("sha256"));
        assert!(!encoded_str.contains("ed25519"));
    }

    #[test]
    fn signable_integrity_fields_dont_affect_output() {
        let d1 = test_dialect("test");
        let mut d2 = test_dialect("test");
        d2.signature = None;
        d2.hash = None;
        d2.protocol = None;

        assert_eq!(to_signable_sexpr(&d1), to_signable_sexpr(&d2));
    }

    #[test]
    fn signable_includes_name() {
        let d = test_dialect("my-dialect");
        let sexpr = to_signable_sexpr(&d);
        let encoded = canonical_encode(&sexpr);
        let encoded_str = core::str::from_utf8(&encoded).unwrap();
        assert!(encoded_str.contains("my-dialect"));
    }

    #[test]
    fn signable_includes_author() {
        let d = test_dialect("test");
        let sexpr = to_signable_sexpr(&d);
        let encoded = canonical_encode(&sexpr);
        let encoded_str = core::str::from_utf8(&encoded).unwrap();
        assert!(encoded_str.contains("@test"));
    }

    #[test]
    fn signable_includes_performatives() {
        let d = test_dialect("test");
        let sexpr = to_signable_sexpr(&d);
        let encoded = canonical_encode(&sexpr);
        let encoded_str = core::str::from_utf8(&encoded).unwrap();
        assert!(encoded_str.contains("greet"));
        assert!(encoded_str.contains("greet-action"));
    }

    #[test]
    fn signable_different_performative_order() {
        let mut d1 = test_dialect("test");
        d1.performatives = vec![
            PerformativeDef {
                role: None,
                name: String::from("a"),
                params: vec![],
                template: SExpr::Atom(Atom::Symbol(String::from("a"))),
            },
            PerformativeDef {
                role: None,
                name: String::from("b"),
                params: vec![],
                template: SExpr::Atom(Atom::Symbol(String::from("b"))),
            },
        ];

        let mut d2 = test_dialect("test");
        d2.performatives = vec![
            PerformativeDef {
                role: None,
                name: String::from("b"),
                params: vec![],
                template: SExpr::Atom(Atom::Symbol(String::from("b"))),
            },
            PerformativeDef {
                role: None,
                name: String::from("a"),
                params: vec![],
                template: SExpr::Atom(Atom::Symbol(String::from("a"))),
            },
        ];

        assert_ne!(
            dialect_canonical_bytes(&d1),
            dialect_canonical_bytes(&d2),
            "r4-002: different performative orderings must produce different bytes"
        );
    }

    #[test]
    fn signable_empty_dialect() {
        let d = Dialect {
            types: Default::default(),
            roles: Vec::new(),
            state: None,
            threads: Default::default(),
            witnesses: Default::default(),
            state_bounds: None,
            causal_locality: Default::default(),
            name: String::from("empty"),
            extends: vec![],
            author: None,
            performatives: vec![],
            resources: ResourceBounds {
                max_depth: 8,
                max_expansion_size: 512,
            },
            examples: vec![],
            signature: None,
            hash: None,
            protocol: None,
            causal_protocol: None,
            shapes: Vec::new(),
        };
        let bytes = dialect_canonical_bytes(&d);
        assert!(!bytes.is_empty());
        // Should still encode validly
        let encoded_str = core::str::from_utf8(&bytes).unwrap();
        assert!(encoded_str.contains("empty"));
    }

    #[test]
    fn signable_all_optional_fields() {
        let d = Dialect {
            types: Default::default(),
            roles: Vec::new(),
            state: None,
            threads: Default::default(),
            witnesses: Default::default(),
            state_bounds: None,
            causal_locality: Default::default(),
            name: String::from("full"),
            extends: vec![String::from("parent1"), String::from("parent2")],
            author: Some(String::from("@author")),
            performatives: vec![PerformativeDef {
                role: None,
                name: String::from("act"),
                params: vec![SExpr::Atom(Atom::Symbol("x".into()))],
                template: SExpr::Atom(Atom::Symbol("do-it".into())),
            }],
            resources: ResourceBounds {
                max_depth: 16,
                max_expansion_size: 1024,
            },
            examples: vec![SExpr::Atom(Atom::Str("example".into()))],
            signature: Some(vec![0xFF]),
            hash: Some(String::from("f1220xxx")),
            protocol: Some(String::from("ed25519")),
            causal_protocol: None,
            shapes: Vec::new(),
        };
        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).unwrap();
        assert!(s.contains("full"));
        assert!(s.contains("parent1"));
        assert!(s.contains("parent2"));
        assert!(s.contains("@author"));
        assert!(s.contains("act"));
        assert!(s.contains("example"));
        // Integrity fields excluded
        assert!(!s.contains("sha256"));
        assert!(!s.contains("ed25519"));
    }

    #[test]
    fn signable_deterministic() {
        let d = test_dialect("test");
        let a = dialect_canonical_bytes(&d);
        let b = dialect_canonical_bytes(&d);
        assert_eq!(a, b, "r4-003: deterministic encoding");
    }

    #[test]
    fn signable_base_dialect() {
        let d = base_dialect();
        let bytes = dialect_canonical_bytes(&d);
        assert!(!bytes.is_empty());
        let s = core::str::from_utf8(&bytes).unwrap();
        assert!(s.contains("cbcl-base"));
        assert!(s.contains("tell"));
        assert!(s.contains("bye"));
    }

    #[test]
    fn signable_name_change_changes_bytes() {
        let d1 = test_dialect("alpha");
        let d2 = test_dialect("beta");
        assert_ne!(dialect_canonical_bytes(&d1), dialect_canonical_bytes(&d2));
    }

    // -- causal_protocol / shapes binding (PR feedback) --

    /// Backwards compatibility: a dialect with `causal_protocol: None` and
    /// empty `shapes` must produce identical canonical bytes after the
    /// signing form was extended — existing signatures keep verifying.
    #[test]
    fn signable_omits_causal_protocol_and_shapes_when_absent() {
        let d = test_dialect("legacy");
        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).unwrap();
        assert!(
            !s.contains("causal-protocol"),
            "absent causal_protocol must not appear in canonical bytes: {s}"
        );
        assert!(
            !s.contains("shapes"),
            "absent shapes must not appear in canonical bytes: {s}"
        );
    }

    #[test]
    fn signable_includes_causal_protocol_when_present() {
        use crate::protocol::{CausalProtocol, NodeRef, StepDecl};
        use alloc::collections::BTreeMap;
        let mut steps = BTreeMap::new();
        steps.insert(
            "begin".into(),
            StepDecl {
                performative: "begin".into(),
                predecessors: vec![],
                successors: vec![NodeRef::Single("ack".into())],
            },
        );
        steps.insert(
            "ack".into(),
            StepDecl {
                performative: "ack".into(),
                predecessors: vec![NodeRef::Single("begin".into())],
                successors: vec![],
            },
        );
        let mut d = test_dialect("with-protocol");
        d.causal_protocol = Some(CausalProtocol { steps });
        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).unwrap();
        assert!(s.contains("causal-protocol"));
        assert!(s.contains("step"));
        assert!(s.contains("begin"));
        assert!(s.contains("ack"));
    }

    #[test]
    fn signable_includes_shapes_when_non_empty() {
        use crate::shape::{ShapeConstraint, ShapeRule, TypeConstraint};
        let mut d = test_dialect("with-shapes");
        d.shapes = vec![ShapeConstraint {
            performative: "act".into(),
            rules: vec![ShapeRule::Require {
                keyword: "target".into(),
                type_constraint: Some(TypeConstraint::String),
                children: vec![],
            }],
        }];
        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).unwrap();
        assert!(s.contains("shapes"));
        assert!(s.contains("require"));
        assert!(s.contains("target"));
    }

    #[test]
    fn signable_changes_when_causal_protocol_changes() {
        use crate::protocol::{CausalProtocol, NodeRef, StepDecl};
        use alloc::collections::BTreeMap;
        fn dialect_with_pred(name: &str) -> Dialect {
            let mut steps = BTreeMap::new();
            steps.insert(
                "begin".into(),
                StepDecl {
                    performative: "begin".into(),
                    predecessors: vec![],
                    successors: vec![NodeRef::Single("ack".into())],
                },
            );
            steps.insert(
                "ack".into(),
                StepDecl {
                    performative: "ack".into(),
                    predecessors: vec![NodeRef::Single(name.into())],
                    successors: vec![],
                },
            );
            let mut d = test_dialect("p");
            d.causal_protocol = Some(CausalProtocol { steps });
            d
        }
        let a = dialect_canonical_bytes(&dialect_with_pred("begin"));
        let b = dialect_canonical_bytes(&dialect_with_pred("other"));
        assert_ne!(
            a, b,
            "mutating a step's predecessor must change canonical bytes"
        );
    }

    #[test]
    fn signable_changes_when_shapes_change() {
        use crate::shape::{ShapeConstraint, ShapeRule, TypeConstraint};
        let mut d1 = test_dialect("s");
        d1.shapes = vec![ShapeConstraint {
            performative: "act".into(),
            rules: vec![ShapeRule::Require {
                keyword: "target".into(),
                type_constraint: Some(TypeConstraint::String),
                children: vec![],
            }],
        }];
        let mut d2 = d1.clone();
        if let Some(s) = d2.shapes.first_mut() {
            s.rules.push(ShapeRule::Require {
                keyword: "priority".into(),
                type_constraint: Some(TypeConstraint::Number),
                children: vec![],
            });
        }
        assert_ne!(
            dialect_canonical_bytes(&d1),
            dialect_canonical_bytes(&d2),
            "adding a shape rule must change canonical bytes"
        );
    }

    // -- Snapshot / golden-bytes guard --------------------------------------
    //
    // These tests pin the *exact* canonical encoding of two carefully-chosen
    // dialects so accidental changes to atom tagging, child ordering, or
    // segment shape break a test instead of silently breaking interop or
    // existing signatures.
    //
    // If you legitimately change the canonical form (and bump
    // CANONICAL_FORM_VERSION), update the snapshot strings below to match
    // and call out the change in the version history doc-comment.

    /// Helper: build a fully-populated v1-shaped dialect (no protocol or
    /// shapes). The bytes here MUST match what was produced before
    /// `(causal-protocol …)` and `(shapes …)` were appended — this is
    /// the backwards-compatibility contract that keeps legacy signatures
    /// verifying.
    fn snapshot_legacy_dialect() -> Dialect {
        Dialect {
            types: Default::default(),
            roles: Vec::new(),
            state: None,
            threads: Default::default(),
            witnesses: Default::default(),
            state_bounds: None,
            causal_locality: Default::default(),
            name: String::from("legacy"),
            extends: vec![String::from("cbcl")],
            author: Some(String::from("@authority")),
            performatives: vec![PerformativeDef {
                role: None,
                name: String::from("act"),
                params: vec![SExpr::Atom(Atom::Symbol("x".into()))],
                template: SExpr::Atom(Atom::Symbol("do".into())),
            }],
            resources: ResourceBounds {
                max_depth: 8,
                max_expansion_size: 512,
            },
            examples: vec![],
            signature: None,
            hash: None,
            protocol: None,
            causal_protocol: None,
            shapes: Vec::new(),
        }
    }

    #[test]
    fn snapshot_legacy_dialect_canonical_bytes() {
        let bytes = dialect_canonical_bytes(&snapshot_legacy_dialect());
        let s = core::str::from_utf8(&bytes).expect("canonical bytes are UTF-8 today");
        // Snapshot. If this fails the encoding has changed; investigate
        // whether it's deliberate (and bump CANONICAL_FORM_VERSION) or
        // accidental.
        let expected = "(8:Sdialect7:Qlegacy(13:Stype-profile23:Qcbcl-flat-v1-unicode16)(6:Stypes)(8:Sextends5:Qcbcl)(7:Sauthor11:Q@authority)\
             (14:Sperformatives(5:Sperf4:Qact(7:Sparams2:Sx)3:Sdo))\
             (10:Sresources2:N84:N512)(9:Sexamples))";
        // Strip whitespace from the literal — the actual bytes have none.
        let expected: String = expected.chars().filter(|c| !c.is_whitespace()).collect();
        assert_eq!(s, expected, "legacy canonical bytes drifted");
    }

    #[test]
    fn snapshot_dialect_with_protocol_and_shapes() {
        use crate::protocol::{CausalProtocol, NodeRef, StepDecl};
        use crate::shape::{ShapeConstraint, ShapeRule, TypeConstraint};
        use alloc::collections::BTreeMap;

        let mut steps = BTreeMap::new();
        steps.insert(
            "begin".into(),
            StepDecl {
                performative: "begin".into(),
                predecessors: vec![],
                successors: vec![NodeRef::Single("act".into())],
            },
        );
        steps.insert(
            "act".into(),
            StepDecl {
                performative: "act".into(),
                predecessors: vec![NodeRef::Single("begin".into())],
                successors: vec![],
            },
        );

        let mut d = snapshot_legacy_dialect();
        d.causal_protocol = Some(CausalProtocol { steps });
        d.shapes = vec![ShapeConstraint {
            performative: "act".into(),
            rules: vec![ShapeRule::Require {
                keyword: "target".into(),
                type_constraint: Some(TypeConstraint::String),
                children: vec![],
            }],
        }];

        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).expect("canonical bytes are UTF-8 today");
        // Note: BTreeMap::values() iterates sorted by key, so `act` appears
        // before `begin` despite the insertion order above.
        let expected = "(8:Sdialect7:Qlegacy(13:Stype-profile23:Qcbcl-flat-v1-unicode16)(6:Stypes)(8:Sextends5:Qcbcl)(7:Sauthor11:Q@authority)\
             (14:Sperformatives(5:Sperf4:Qact(7:Sparams2:Sx)3:Sdo))\
             (10:Sresources2:N84:N512)(9:Sexamples)\
             (16:Scausal-protocol\
             (5:Sstep4:Qact(13:Spredecessors(7:Ssingle6:Qbegin))(11:Ssuccessors))\
             (5:Sstep6:Qbegin(13:Spredecessors)(11:Ssuccessors(7:Ssingle4:Qact))))\
             (7:Sshapes(6:Sshape4:Qact(8:Srequire7:Qtarget(5:Stype7:Sstring)))))";
        let expected: String = expected.chars().filter(|c| !c.is_whitespace()).collect();
        assert_eq!(s, expected, "v2 canonical bytes drifted");
    }

    #[test]
    fn nested_shape_children_appear_in_canonical_bytes() {
        use crate::shape::{ShapeConstraint, ShapeRule, TypeConstraint};

        // Require :params (list) containing :step (string) containing
        // :id (number).
        let mut d = test_dialect("nested");
        d.shapes = vec![ShapeConstraint {
            performative: "act".into(),
            rules: vec![ShapeRule::Require {
                keyword: "params".into(),
                type_constraint: Some(TypeConstraint::List),
                children: vec![ShapeRule::Require {
                    keyword: "step".into(),
                    type_constraint: Some(TypeConstraint::String),
                    children: vec![ShapeRule::Optional {
                        keyword: "id".into(),
                        type_constraint: Some(TypeConstraint::Number),
                        default: None,
                        children: vec![],
                    }],
                }],
            }],
        }];

        let bytes = dialect_canonical_bytes(&d);
        let s = core::str::from_utf8(&bytes).unwrap();

        // Each nested keyword/type and the surrounding rule symbols must
        // all be present, exercising the recursive `shape_rule_to_sexpr`.
        for needle in [
            "shapes", "shape", "require", "params", "list", "step", "string", "optional", "id",
            "number",
        ] {
            assert!(
                s.contains(needle),
                "missing `{needle}` in nested-shape canonical encoding: {s}"
            );
        }

        // Add a sibling Optional with a default and verify the bytes change.
        let mut d2 = d.clone();
        if let Some(shape) = d2.shapes.first_mut() {
            if let Some(ShapeRule::Require { children, .. }) = shape.rules.first_mut() {
                children.push(ShapeRule::Optional {
                    keyword: "tag".into(),
                    type_constraint: None,
                    default: Some(SExpr::Atom(Atom::Str("none".into()))),
                    children: vec![],
                });
            }
        }
        assert_ne!(
            dialect_canonical_bytes(&d),
            dialect_canonical_bytes(&d2),
            "adding a sibling shape rule must change canonical bytes"
        );
    }

    #[test]
    fn canonical_form_version_is_nine() {
        // Pin the version constant so changes are deliberate.
        assert_eq!(CANONICAL_FORM_VERSION, 9);
    }

    // ---- SPEC-015 REQ-709: causal-locality mode is signature-bound ----

    #[test]
    fn reject_mode_dialect_keeps_v3_bytes() {
        // The default mode adds nothing: reject-mode dialects (including
        // every pre-v4 dialect) produce byte-identical canonical output.
        let d = test_dialect("t");
        let s = alloc::string::String::from_utf8(dialect_canonical_bytes(&d)).unwrap();
        assert!(
            !s.contains("causal-locality"),
            "reject mode must not appear in canonical bytes: {s}"
        );
    }

    #[test]
    fn flipping_to_derive_changes_signable_bytes() {
        use crate::role::{CausalLocality, EnvelopeRoutes};
        let d1 = test_dialect("t");
        let mut d2 = test_dialect("t");
        d2.causal_locality = CausalLocality::Derive(EnvelopeRoutes::default());
        assert_ne!(
            dialect_canonical_bytes(&d1),
            dialect_canonical_bytes(&d2),
            "the derive mode must be signature-bound (REQ-709)"
        );
    }

    #[test]
    fn derived_routes_do_not_affect_signable_bytes() {
        use crate::role::{CausalLocality, EnvelopeRoutes};
        use alloc::collections::{BTreeMap, BTreeSet};
        // Recording the install-derived table must not perturb the signed
        // form — the R4 check precedes derivation recording at install.
        let mut d1 = test_dialect("t");
        d1.causal_locality = CausalLocality::Derive(EnvelopeRoutes::default());
        let mut d2 = test_dialect("t");
        let mut routes = BTreeMap::new();
        let mut to = BTreeSet::new();
        to.insert(String::from("warehouse"));
        routes.insert(String::from("accept"), to);
        d2.causal_locality = CausalLocality::Derive(EnvelopeRoutes(routes));
        assert_eq!(dialect_canonical_bytes(&d1), dialect_canonical_bytes(&d2));
    }

    // ====================================================================
    // Phase 5: Hash alignment test
    // ====================================================================

    #[test]
    fn hash_and_sign_use_same_canonical_bytes() {
        let d = test_dialect("test");
        // Both hash and signature computation should use dialect_canonical_bytes
        let bytes_for_sign = dialect_canonical_bytes(&d);
        let bytes_for_hash = dialect_canonical_bytes(&d);
        assert_eq!(bytes_for_sign, bytes_for_hash);
    }

    // ====================================================================
    // Phase 6: Test vectors
    // ====================================================================

    #[test]
    fn test_vector_atom_symbol_abc() {
        // Symbol "abc" -> octets "Sabc" (4 bytes) -> "4:Sabc"
        assert_eq!(
            canonical_encode(&SExpr::Atom(Atom::Symbol("abc".into()))),
            b"4:Sabc"
        );
    }

    #[test]
    fn test_vector_atom_num_negative_99() {
        // Num(-99) -> octets "N-99" (4 bytes) -> "4:N-99"
        assert_eq!(canonical_encode(&SExpr::Atom(Atom::Num(-99))), b"4:N-99");
    }

    #[test]
    fn test_vector_list_tell_hi() {
        // (tell "hi") -> (5:Stell3:Qhi)
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Symbol("tell".into())),
            SExpr::Atom(Atom::Str("hi".into())),
        ]);
        assert_eq!(canonical_encode(&e), b"(5:Stell3:Qhi)");
    }

    #[test]
    fn test_vector_keyword_action() {
        // Keyword "action" -> octets "Kaction" (7 bytes) -> "7:Kaction"
        assert_eq!(
            canonical_encode(&SExpr::Atom(Atom::Keyword("action".into()))),
            b"7:Kaction"
        );
    }

    #[test]
    fn test_vector_bool_pair() {
        // (#t #f) -> (2:Bt2:Bf)
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Bool(true)),
            SExpr::Atom(Atom::Bool(false)),
        ]);
        assert_eq!(canonical_encode(&e), b"(2:Bt2:Bf)");
    }

    #[test]
    fn test_vector_nested_effect() {
        // (effect send-message) -> (7:Seffect13:Ssend-message)
        let e = SExpr::List(vec![
            SExpr::Atom(Atom::Symbol("effect".into())),
            SExpr::Atom(Atom::Symbol("send-message".into())),
        ]);
        assert_eq!(canonical_encode(&e), b"(7:Seffect13:Ssend-message)");
    }

    #[test]
    fn test_vector_empty_string() {
        // Str("") -> octets "Q" (1 byte) -> "1:Q"
        assert_eq!(
            canonical_encode(&SExpr::Atom(Atom::Str(String::new()))),
            b"1:Q"
        );
    }

    #[test]
    fn test_vector_num_zero() {
        // Num(0) -> octets "N0" (2 bytes) -> "2:N0"
        assert_eq!(canonical_encode(&SExpr::Atom(Atom::Num(0))), b"2:N0");
    }

    // ---- SPEC-014 REQ-624: role annotations are signature-bound ----

    #[test]
    fn role_free_dialect_has_no_roles_segment() {
        let d = test_dialect("t");
        let sexpr = to_signable_sexpr(&d);
        let rendered = alloc::format!("{sexpr}");
        assert!(!rendered.contains("(roles"));
        assert!(!rendered.contains("role-decl"));
    }

    #[test]
    fn stripping_roles_changes_signable_bytes() {
        use crate::role::{RoleCardinality, RoleDecl};
        let mut d = test_dialect("t");
        let bytes_before = dialect_canonical_bytes(&d);
        d.roles.push(RoleDecl {
            name: String::from("server"),
            cardinality: RoleCardinality::Singleton,
        });
        let bytes_with_roles = dialect_canonical_bytes(&d);
        assert_ne!(bytes_before, bytes_with_roles);
    }

    #[test]
    fn stripping_from_to_changes_signable_bytes() {
        use crate::role::RoleAnnotation;
        use alloc::collections::BTreeSet;
        let mut d = test_dialect("t");
        let bytes_before = dialect_canonical_bytes(&d);
        let mut to = BTreeSet::new();
        to.insert(String::from("client"));
        if let Some(p) = d.performatives.first_mut() {
            p.role = Some(RoleAnnotation {
                from: String::from("server"),
                to,
            });
        }
        let bytes_annotated = dialect_canonical_bytes(&d);
        assert_ne!(bytes_before, bytes_annotated);
    }

    // ---- dialect content hash (SPEC-014 REQ-628) ----

    #[test]
    fn dialect_hash_has_sha256_hex64_form() {
        let h = dialect_hash(&test_dialect("t"));
        let hex = h.strip_prefix("f1220").expect("f1220 prefix");
        assert_eq!(hex.len(), 64);
        assert!(hex
            .chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)));
    }

    #[test]
    fn dialect_hash_is_deterministic() {
        assert_eq!(
            dialect_hash(&test_dialect("t")),
            dialect_hash(&test_dialect("t"))
        );
    }

    #[test]
    fn dialect_hash_ignores_integrity_fields() {
        // signature/hash/protocol are excluded from the signable form, so
        // stamping the computed hash back onto the dialect is a fixpoint.
        let d1 = test_dialect("t");
        let mut d2 = test_dialect("t");
        d2.signature = None;
        d2.hash = Some(dialect_hash(&d1));
        d2.protocol = None;
        assert_eq!(dialect_hash(&d1), dialect_hash(&d2));
    }

    #[test]
    fn dialect_hash_changes_on_content_change() {
        let d1 = test_dialect("t");
        let mut d2 = test_dialect("t");
        d2.performatives[0].name = String::from("salute");
        assert_ne!(dialect_hash(&d1), dialect_hash(&d2));
    }

    #[test]
    fn recipient_set_order_is_canonical() {
        use crate::role::RoleAnnotation;
        use alloc::collections::BTreeSet;
        let mk = |names: &[&str]| {
            let mut d = test_dialect("t");
            let mut to = BTreeSet::new();
            for n in names {
                to.insert(String::from(*n));
            }
            if let Some(p) = d.performatives.first_mut() {
                p.role = Some(RoleAnnotation {
                    from: String::from("server"),
                    to,
                });
            }
            dialect_canonical_bytes(&d)
        };
        assert_eq!(mk(&["a", "b"]), mk(&["b", "a"]));
    }
}
