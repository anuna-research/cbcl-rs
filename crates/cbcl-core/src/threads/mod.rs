//! Immutable, typed references to independently authenticated thread roots.
//! Source names are an authoring convenience. Only an exact dialect pin
//! reaches canonical encoding, signing and replay.
use crate::{
    canonical::dialect_hash,
    dialect::{Dialect, DialectRegistry},
    message::{Message, WrapperType},
    role::{parse_dialect_pin, parse_wrapper_cast, Cast},
    sexpr::{Atom, SExpr},
    state::wire_address,
    store::ContentHash,
    witness::{self, Evidence, Profiles, Verdict},
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use Verdict::*;

mod graph;
use graph::Node;

const MAX_BINDINGS: usize = 32;
const MAX_ROOTS: usize = 256;

/// The hash of the complete signable dialect, including its name.
/// A symbolic source reference can never inhabit this type, even via serde.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(try_from = "String")
)]
pub struct DialectPin(String);

impl TryFrom<String> for DialectPin {
    type Error = String;

    fn try_from(pin: String) -> Result<Self, String> {
        crate::multihash::decode(&pin)
            .map(|_| Self(pin))
            .ok_or_else(|| {
                "expected a canonical thread dialect hash (f1220 and 64 lowercase hex digits)"
                    .into()
            })
    }
}

impl DialectPin {
    pub fn as_str(&self) -> &str {
        &self.0
    }

    fn resolve(name: &str, registry: Option<&DialectRegistry>) -> Result<Self, String> {
        let mut found = None;
        for source in registry
            .into_iter()
            .flat_map(DialectRegistry::iter)
            .filter(|d| d.name == name)
        {
            // Installation may retain a declared :hash for later verification.
            // Never copy an unchecked claim into another signed dialect.
            let pin = dialect_hash(source);
            if source.hash.as_ref() != Some(&pin) {
                return Err(format!("unverified thread dialect hash for {name}"));
            }
            if found.as_ref().is_some_and(|prior| prior != &pin) {
                return Err(format!(
                    "ambiguous thread dialect {name}, specify its exact hash"
                ));
            }
            found = Some(pin);
        }
        found.map(Self).ok_or_else(|| format!(
            "unknown thread dialect {name}, define it earlier in (dialects ...) or specify its exact hash"
        ))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ThreadDecl {
    pub name: String,
    pub dialect: DialectPin,
}

fn symbol(value: &SExpr) -> Result<&str, String> {
    match value {
        SExpr::Atom(Atom::Symbol(s)) if !s.is_empty() && s.len() <= 256 => Ok(s),
        _ => Err("expected a thread name of at most 256 bytes".into()),
    }
}

fn pairs(rows: &[SExpr]) -> Result<Vec<(&str, &SExpr)>, String> {
    if !(1..=MAX_BINDINGS).contains(&rows.len()) {
        return Err("expected 1 to 32 thread names".into());
    }
    let mut names = BTreeSet::new();
    rows.iter()
        .map(|row| {
            let SExpr::List(xs) = row else {
                return Err("expected a thread binding".into());
            };
            let [key, value] = xs.as_slice() else {
                return Err("expected (name value)".into());
            };
            let key = symbol(key)?;
            if !names.insert(key) {
                return Err(format!("duplicate thread {key}"));
            }
            Ok((key, value))
        })
        .collect()
}

/// A stand-alone declaration must carry the exact source dialect hash.
pub fn parse_declaration(rows: &[SExpr]) -> Result<Vec<ThreadDecl>, String> {
    parse_declaration_in(rows, None)
}

/// Resolve symbolic references before constructing the signable dialect.
/// Both spellings of an explicit pin have the same canonical symbol encoding.
pub fn parse_declaration_in(
    rows: &[SExpr],
    registry: Option<&DialectRegistry>,
) -> Result<Vec<ThreadDecl>, String> {
    pairs(rows)?
        .into_iter()
        .map(|(name, value)| {
            let dialect = match value {
                SExpr::Atom(Atom::Str(pin)) => DialectPin::try_from(pin.clone())?,
                _ => {
                    let target = symbol(value)?;
                    if target.starts_with(crate::multihash::TEXT_PREFIX) {
                        DialectPin::try_from(String::from(target))?
                    } else {
                        DialectPin::resolve(target, registry)?
                    }
                }
            };
            Ok(ThreadDecl {
                name: name.into(),
                dialect,
            })
        })
        .collect()
}

/// Signed order of local aliases and canonical full dialect pins.
pub fn declaration(decls: &[ThreadDecl]) -> SExpr {
    let sym = |v: &str| SExpr::Atom(Atom::Symbol(v.into()));
    let mut xs = vec![sym("threads")];
    xs.extend(
        decls
            .iter()
            .map(|t| SExpr::List(vec![sym(&t.name), sym(t.dialect.as_str())])),
    );
    SExpr::List(xs)
}

pub(crate) fn validate(d: &Dialect) -> Result<(), String> {
    if d.threads.is_empty() {
        return Ok(());
    }
    if d.roles.is_empty() {
        return Err("thread bindings require a sealed cast".into());
    }
    let SExpr::List(xs) = declaration(&d.threads) else {
        unreachable!()
    };
    pairs(&xs[1..]).map(|_| ())
}

pub(crate) fn is_root(m: &Message) -> bool {
    matches!(
        m.wrapper_type(),
        Some(WrapperType::WithRoles | WrapperType::WithThreads)
    )
}

/// Only the outermost root envelope may bind threads. Transport envelopes
/// are handled by the caller, never silently reinterpreted as nominations.
pub(crate) fn split(m: &Message) -> (&Message, Option<&[SExpr]>) {
    if let Message::Wrapped {
        wrapper: WrapperType::WithThreads,
        params,
        content,
    } = m
    {
        (content, Some(params))
    } else {
        (m, None)
    }
}

pub(crate) fn hidden(mut m: &Message) -> bool {
    loop {
        match m {
            Message::Wrapped {
                wrapper: WrapperType::WithThreads,
                ..
            } => return true,
            Message::Wrapped { content, .. } | Message::Dialect { inner: content, .. } => {
                m = content
            }
            _ => return false,
        }
    }
}

/// Parse the entire sealed nomination. Bindings must cover the declaration
/// exactly. The inner dialect pin is mandatory for thread-bearing roots.
pub fn parse_root(d: &Dialect, m: &Message) -> Result<Cast, String> {
    let (inner, threads) = split(m);
    let Message::Wrapped {
        wrapper: WrapperType::WithRoles,
        params,
        ..
    } = inner
    else {
        return Err("expected with-roles inside the sealed root".into());
    };
    if hidden(inner) {
        return Err("misplaced with-threads".into());
    }
    let mut cast = parse_wrapper_cast(params, &d.roles).map_err(|e| format!("{e}"))?;
    match threads {
        None if d.threads.is_empty() => return Ok(cast),
        Some([SExpr::List(rows)]) if !d.threads.is_empty() => {
            validate(d)?;
            if cast.dialect_pin.as_deref() != Some(dialect_hash(d).as_str()) {
                return Err("thread root requires the governing dialect pin".into());
            }
            for (name, address) in pairs(rows)? {
                cast.threads.insert(
                    name.into(),
                    parse_dialect_pin(address).map_err(|e| format!("{e}"))?,
                );
            }
        }
        _ => return Err("missing or unexpected with-threads bindings".into()),
    }
    if !complete(d, &cast) {
        return Err("thread bindings do not match declarations".into());
    }
    Ok(cast)
}

fn complete(d: &Dialect, cast: &Cast) -> bool {
    d.threads.len() == cast.threads.len()
        && d.threads.iter().all(|t| cast.threads.contains_key(&t.name))
}

/// Created only by the authenticating admission monitor. This certifies local
/// structure and authorship, *not* acceptance. Recheck obligations on replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThreadRoot {
    pub(crate) dialect: Dialect,
    pub(crate) message: Message,
    pub(crate) cast: Cast,
}

impl ThreadRoot {
    pub fn address(&self) -> String {
        wire_address(&self.message)
    }
    pub fn message(&self) -> &Message {
        &self.message
    }
    pub fn dialect(&self) -> &Dialect {
        &self.dialect
    }
    pub fn cast(&self) -> &Cast {
        &self.cast
    }
}

impl Evidence {
    pub fn insert_thread(&mut self, root: ThreadRoot) -> Result<(), String> {
        let pin = root.address();
        if let Some(old) = self.roots.get(&pin) {
            if old != &root {
                return Err("conflicting sealed root".into());
            }
        } else {
            self.roots.insert(pin, root);
        }
        Ok(())
    }
}

/// Compile only the reachable closure. Intern addresses before expansion so a
/// diamond has one node per root and cycles never recurse through the host.
pub(crate) fn verify(
    local: Verdict,
    d: &Dialect,
    cast: &Cast,
    root: &ContentHash,
    objects: &Evidence,
    profiles: &dyn Profiles,
    trace: &mut witness::Trace,
) -> Verdict {
    use witness::{Dependency, Frame};
    if !complete(d, cast) {
        return trace.invalid("incomplete thread bindings");
    }
    if d.threads.is_empty() {
        return local;
    }
    let roots = &objects.roots;
    let mut ids = BTreeMap::from([(root.0.as_str(), 0)]);
    let mut order = vec![root.0.as_str()];
    let mut nodes = Vec::new();
    while nodes.len() < order.len() {
        let pin = order[nodes.len()];
        let (decls, bindings, mut value) = if nodes.is_empty() {
            (d, cast, local)
        } else if let Some(child) = roots.get(pin) {
            let mark = trace.mark();
            let local = witness::verify_local(
                &child.dialect,
                &child.message,
                &child.cast,
                &ContentHash(pin.into()),
                objects,
                profiles,
                trace,
            );
            trace.wrap(mark, || Frame::Thread(pin.into()));
            (&child.dialect, &child.cast, local)
        } else {
            nodes.push(Node {
                local: trace.missing(|| Dependency::Thread(pin.into())),
                deps: Vec::new(),
            });
            continue;
        };
        let mut deps = Vec::new();
        for t in &decls.threads {
            let Some(address) = bindings.threads.get(&t.name) else {
                return trace.invalid("missing sealed thread binding");
            };
            if let Some(child) = roots.get(address) {
                // AdmissionMonitor checked the installed hash and the root's
                // :dialect against the same canonical bytes before export.
                if child.dialect.hash.as_deref() != Some(t.dialect.as_str()) {
                    let mark = trace.mark();
                    value =
                        trace.invalid("source dialect does not match the pinned thread dialect");
                    trace.wrap(mark, || Frame::Thread(address.clone()));
                }
            }
            let id = *ids.entry(address.as_str()).or_insert_with(|| {
                order.push(address);
                order.len() - 1
            });
            if order.len() > MAX_ROOTS {
                return trace.invalid("too many reachable thread roots");
            }
            deps.push(id);
        }
        nodes.push(Node { local: value, deps });
    }
    let result = graph::evaluate(&nodes);
    if result == Invalid && nodes.iter().all(|node| node.local != Invalid) {
        trace.invalid("circular thread justification");
    }
    result
}

/// A verifier sees only names sealed in its own root. A supplied digest
/// selects a historical observation and confers no freshness guarantee.
#[derive(Clone, Copy)]
pub struct BoundThreads<'a> {
    cast: &'a Cast,
    objects: &'a Evidence,
}

impl<'a> BoundThreads<'a> {
    /// Inspect a sealed cast with its authenticated source records. This does not establish admission.
    pub fn new(cast: &'a Cast, objects: &'a Evidence) -> Self {
        Self { cast, objects }
    }

    pub fn address(&self, name: &str) -> Result<&'a str, Verdict> {
        self.cast
            .threads
            .get(name)
            .map(String::as_str)
            .ok_or(Invalid)
    }

    pub fn root(&self, name: &str) -> Result<&'a ThreadRoot, Verdict> {
        self.objects.roots.get(self.address(name)?).ok_or(Unknown)
    }

    /// The pin commits to the complete source cut. Check provenance separately
    /// so an equally populated set from another field or thread cannot stand in.
    pub fn snapshot(
        &self,
        name: &str,
        field: &str,
        pin: &str,
    ) -> Result<&'a witness::StateSnapshot, Verdict> {
        if crate::multihash::decode(pin).is_none() {
            return Err(Invalid);
        }
        let root = self.root(name)?;
        let snapshot = self.objects.snapshots.get(pin).ok_or(Unknown)?;
        let (address, hash, source_field) = snapshot.source.as_ref().ok_or(Unknown)?;
        if address != self.address(name)?
            || Some(hash) != root.dialect.hash.as_ref()
            || source_field != field
        {
            return Err(Invalid);
        }
        Ok(snapshot)
    }
}
