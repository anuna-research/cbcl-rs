//! Source-first bindings shared by all verification languages.
use super::*;
use crate::threads::BoundThreads;
use alloc::format;
use program::{application_field, form};

pub(super) enum Cut<'a> {
    Pinned(&'a str),
    Content(&'a str),
}

pub(super) enum Source<'a> {
    Set(&'a str),
    Thread {
        alias: &'a str,
        field: &'a str,
        cut: Cut<'a>,
    },
}

/// Compile once per named verifier, independently of the number of goals.
pub(super) struct Block<'a> {
    adapter: &'a str,
    /// Predicates bind explicit arguments. Theories bind slots in the query.
    pub parameters: Option<&'a SExpr>,
    semantics: &'a str,
    fuel: u64,
    declarations: Vec<&'a SExpr>,
    sources: BTreeMap<&'a str, Source<'a>>,
}

pub(super) fn name(x: &SExpr) -> Result<&str, String> {
    let s = sym(x)?;
    if s.is_empty() || s.starts_with('?') || s.len() > 256 {
        return Err("expected a non-variable binding name of at most 256 bytes".into());
    }
    Ok(s)
}

impl<'a> Block<'a> {
    pub fn parse(
        parameters: Option<&'a SExpr>,
        body: &'a SExpr,
        d: &Dialect,
        sets: &BTreeMap<&str, Set<'_>>,
    ) -> Result<Self, String> {
        if let Some(params) = parameters {
            let params = list(params)?;
            if params.len() > 32 {
                return Err("resource-limit: witness predicate arity".into());
            }
            let mut names = BTreeSet::new();
            for param in params {
                if !names.insert(name(param)?) {
                    return Err("duplicate predicate parameter".into());
                }
            }
        }
        let ("lang", [adapter, forms @ ..]) = form(body)? else {
            return Err("expected (lang adapter (semantics digest fuel) ...)".into());
        };
        let (header, forms) = forms.split_first().ok_or("missing language semantics")?;
        let ("semantics", [SExpr::Atom(Atom::Str(pin)), SExpr::Atom(Atom::Num(fuel))]) =
            form(header)?
        else {
            return Err("expected (semantics digest fuel) first in language block".into());
        };
        if multihash::decode(pin).is_none() || !(1..=MAX_LANGUAGE_FUEL).contains(fuel) {
            return Err("invalid language semantics digest or fuel".into());
        }
        let mut block = Self {
            adapter: name(adapter)?,
            parameters,
            semantics: pin,
            fuel: *fuel as u64,
            declarations: Vec::new(),
            sources: BTreeMap::new(),
        };
        for x in forms {
            let (head, args) = form(x)?;
            if head == "semantics" {
                return Err("duplicate language semantics".into());
            }
            if head != "from" {
                block.declarations.push(x);
                continue;
            }
            let [source, local] = args else {
                return Err("expected (from source local-name)".into());
            };
            let local = name(local)?;
            let source = Source::parse(source, d, sets)?;
            if block.sources.insert(local, source).is_some() {
                return Err(format!("duplicate language input {local}"));
            }
        }
        Ok(block)
    }

    pub fn check_scope(&self, scope: Scope) -> Result<(), String> {
        if scope == Scope::Cast
            && self.sources.values().any(|s| {
                matches!(
                    s,
                    Source::Thread {
                        cut: Cut::Content(_),
                        ..
                    }
                )
            })
        {
            return Err("content requires an act witness".into());
        }
        Ok(())
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Goal<'a> {
    pub name: &'a str,
    pub goal: &'a SExpr,
    pub scope: Scope,
}

impl Goal<'_> {
    pub fn frame(&self, lang: &Language<'_>, phase: Phase) -> Frame {
        Frame::Verifier {
            name: self.name.into(),
            adapter: lang.name.into(),
            phase,
        }
    }

    pub fn language<'a>(&'a self, program: &'a Program<'_>) -> Language<'a> {
        let block = &program.verifiers[self.name];
        Language {
            name: block.adapter,
            needs_evidence: block.parameters.is_some(),
            semantics: block.semantics,
            fuel: block.fuel,
            declarations: &block.declarations,
            sources: &block.sources,
            scope: self.scope,
            goal: self.goal,
        }
    }
}

/// Adapter view of a signed language block and one judgement. Source
/// selectors remain private to CBCL. The adapter sees their local names.
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "witness-runtime"), allow(dead_code))]
pub(super) struct Language<'a> {
    pub needs_evidence: bool,
    pub semantics: &'a str,
    pub fuel: u64,
    pub name: &'a str,
    pub declarations: &'a [&'a SExpr],
    pub goal: &'a SExpr,
    pub scope: Scope,
    pub(super) sources: &'a BTreeMap<&'a str, Source<'a>>,
}

impl<'a> Language<'a> {
    pub fn input_names(&self) -> impl ExactSizeIterator<Item = &'a str> + Clone {
        self.sources.keys().copied()
    }

    pub(super) fn resolve(
        &self,
        ctx: &'a eval::Context<'a>,
        trace: &mut Trace,
    ) -> Result<BTreeMap<&'a str, SetInput<'a>>, Verdict> {
        let mut inputs = BTreeMap::new();
        let mut missing = false;
        for (&local, source) in self.sources {
            let mark = trace.mark();
            let resolved = source.resolve(ctx, trace);
            trace.wrap(mark, || match source {
                Source::Thread { alias, field, .. } => Frame::Projection {
                    alias: (*alias).into(),
                    field: (*field).into(),
                },
                Source::Set(name) => Frame::Set((*name).into()),
            });
            trace.wrap(mark, || Frame::Input(local.into()));
            match resolved {
                Ok(value) => {
                    inputs.insert(local, value);
                }
                // Check later selectors too. A known mismatch takes precedence
                // over missing evidence regardless of declaration order.
                Err(Unknown) => missing = true,
                Err(v) => return Err(v),
            }
        }
        if missing {
            Err(Unknown)
        } else {
            Ok(inputs)
        }
    }
}

impl<'s> Source<'s> {
    fn parse(x: &'s SExpr, d: &Dialect, sets: &BTreeMap<&str, Set<'_>>) -> Result<Self, String> {
        if let SExpr::Atom(_) = x {
            let set = name(x)?;
            if !sets.contains_key(set) {
                return Err(format!("undeclared input set {set}"));
            }
            return Ok(Self::Set(set));
        }
        let ("thread", [alias, field, at]) = form(x)? else {
            return Err("expected (thread alias field (at snapshot-pin))".into());
        };
        let alias = name(alias)?;
        if !d.threads.iter().any(|t| t.name == alias) {
            return Err(format!("undeclared thread {alias}"));
        }
        let ("at", [selector]) = form(at)? else {
            return Err("historical thread reads require (at snapshot-pin)".into());
        };
        let cut = match selector {
            SExpr::Atom(Atom::Str(pin)) if multihash::decode(pin).is_some() => Cut::Pinned(pin),
            _ => {
                let ("content", [SExpr::Atom(Atom::Keyword(k))]) = form(selector)? else {
                    return Err("expected snapshot digest or (content :field)".into());
                };
                if !application_field(k) {
                    return Err(format!(":{k} is not an application field"));
                }
                Cut::Content(k)
            }
        };
        Ok(Self::Thread {
            alias,
            field: name(field)?,
            cut,
        })
    }

    fn resolve<'a>(
        &self,
        ctx: &'a eval::Context<'a>,
        trace: &mut Trace,
    ) -> Result<SetInput<'a>, Verdict> {
        match self {
            Self::Set(s) => match ctx.program.sets.get(*s).ok_or(Invalid)? {
                Set::Literal(atoms) => Ok(SetInput::Literal(atoms)),
                Set::Snapshot(pin) => Ok(SetInput::Snapshot(
                    ctx.objects
                        .snapshots
                        .get(*pin)
                        .ok_or_else(|| trace.missing(|| Dependency::Snapshot((*pin).into())))?,
                )),
            },
            Self::Thread { alias, field, cut } => {
                let pin = match cut {
                    Cut::Pinned(pin) => *pin,
                    Cut::Content(k) => {
                        let Some(SExpr::Atom(Atom::Str(pin))) = ctx.content.select(Some(k)) else {
                            return Err(
                                trace.note(Invalid, || Reason::BadContent(Some((*k).into())))
                            );
                        };
                        pin.as_str()
                    }
                };
                let bound = BoundThreads::new(ctx.cast, ctx.objects);
                bound
                    .snapshot(alias, field, pin)
                    .map(SetInput::Snapshot)
                    .map_err(|v| {
                        if v == Unknown {
                            if let Ok(root) = bound.address(alias) {
                                if bound.root(alias).is_err() {
                                    trace.missing(|| Dependency::Thread(root.into()));
                                }
                            }
                            if ctx
                                .objects
                                .snapshots
                                .get(pin)
                                .and_then(|s| s.source.as_ref())
                                .is_none()
                            {
                                trace.missing(|| Dependency::Snapshot(pin.into()));
                            }
                        } else {
                            trace.invalid(
                                "invalid cut or mismatched source thread, field or dialect",
                            );
                        }
                        v
                    })
            }
        }
    }
}
