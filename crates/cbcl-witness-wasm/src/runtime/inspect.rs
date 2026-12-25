use super::{trap, LanguageModule, Trap, MAX_REQUEST};
use crate::inspection::{CheckContext, DescribeContext, Description, MAX_REPLY};
use alloc::{string::String, vec};
use cbcl_core::{
    dialect::Dialect,
    sexpr::{is_symbol_char, Atom, SExpr},
    shape::{ShapeRule, TypeConstraint},
    witness::{obligations, Obligation},
};
use serde::{de::DeserializeOwned, Serialize};

/// Tooling errors never participate in CBCL admission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InspectionError {
    MissingTarget,
    PinMismatch,
    Unsupported,
    RequestTooLarge,
    Trap(Trap),
    MalformedReply,
    Diagnostic(String),
}
use InspectionError::*;

impl LanguageModule {
    fn selected<'a>(
        &self,
        d: &'a Dialect,
        target: Option<&str>,
    ) -> Result<(DescribeContext, Obligation<'a>), InspectionError> {
        let rule = obligations(d)
            .map_err(Diagnostic)?
            .get(&target)
            .copied()
            .ok_or(MissingTarget)?;
        if rule.pin != self.semantics() {
            return Err(PinMismatch);
        }
        Ok((
            DescribeContext {
                name: rule.language.into(),
                pin: rule.pin.into(),
            },
            rule,
        ))
    }

    /// Ask the pinned implementation for its topics or one operator's meaning.
    /// Only the language name, its pin and the optional topic enter the guest.
    pub fn describe(
        &self,
        d: &Dialect,
        target: Option<&str>,
        topic: Option<&str>,
    ) -> Result<SExpr, InspectionError> {
        let (language, _) = self.selected(d, target)?;
        self.help(language, topic)
    }

    fn help(
        &self,
        language: DescribeContext,
        topic: Option<&str>,
    ) -> Result<SExpr, InspectionError> {
        let entries: Description = self.query_guest("cbcl_describe", &(&language, topic))?;
        let mut output = vec![
            SExpr::Atom(Atom::Symbol("language".into())),
            SExpr::Atom(Atom::Str(language.name)),
            SExpr::Atom(Atom::Keyword("pin".into())),
            SExpr::Atom(Atom::Str(language.pin)),
        ];
        for (name, text) in entries {
            if name.is_empty() || !name.chars().all(is_symbol_char) {
                return Err(MalformedReply);
            }
            output.push(SExpr::List(vec![
                SExpr::Atom(Atom::Symbol(name)),
                SExpr::Atom(Atom::Str(text)),
            ]));
        }
        Ok(SExpr::List(output))
    }

    /// Check the signed policy against its dialect before any act exists.
    /// A successful check is advisory. Verification always rechecks the policy.
    pub fn check(&self, d: &Dialect, target: Option<&str>) -> Result<(), InspectionError> {
        let (language, rule) = self.selected(d, target)?;
        self.check_policy(d, target, language, rule)
    }

    fn check_policy(
        &self,
        d: &Dialect,
        target: Option<&str>,
        language: DescribeContext,
        rule: Obligation<'_>,
    ) -> Result<(), InspectionError> {
        let mut fields = vec![];
        for shape in d
            .shapes
            .iter()
            .filter(|s| Some(s.performative.as_str()) == target)
        {
            for constraint in &shape.rules {
                if let ShapeRule::Require {
                    keyword,
                    type_constraint: Some(ty),
                    ..
                }
                | ShapeRule::Optional {
                    keyword,
                    type_constraint: Some(ty),
                    ..
                } = constraint
                {
                    // A custom contract with no known representation is opaque.
                    if let Some(ty) = ty.representation() {
                        if !matches!(ty, TypeConstraint::Contract(_)) {
                            fields.push((keyword.clone(), ty));
                        }
                    }
                }
            }
        }
        let ctx = CheckContext {
            language,
            dialect: d.name.clone(),
            target: target.map(String::from),
            fields,
        };
        self.query_guest("cbcl_check", &(ctx, rule.policy))
    }

    /// Evaluate a read-only (lang name (describe [topic])) or (lang name (check))
    /// against an installed target. The dialect supplies the pin and policy.
    /// A verification call requires the authenticated admission path.
    pub fn inspect(
        &self,
        d: &Dialect,
        target: Option<&str>,
        form: &SExpr,
    ) -> Result<SExpr, InspectionError> {
        let malformed =
            || Diagnostic("expected (lang name (describe [topic])) or (lang name (check))".into());
        let SExpr::List(xs) = form else {
            return Err(malformed());
        };
        let [lang, SExpr::Atom(Atom::Symbol(name)), SExpr::List(call)] = xs.as_slice() else {
            return Err(malformed());
        };
        if !lang.is_symbol("lang") {
            return Err(malformed());
        }
        let (language, rule) = self.selected(d, target)?;
        if language.name != *name {
            return Err(Diagnostic("language differs from signed witness".into()));
        }
        match call.as_slice() {
            [op] if op.is_symbol("describe") => self.help(language, None),
            [op, SExpr::Atom(Atom::Symbol(topic))] if op.is_symbol("describe") => {
                self.help(language, Some(topic))
            }
            [op] if op.is_symbol("check") => {
                self.check_policy(d, target, language, rule)?;
                Ok(SExpr::List(vec![SExpr::Atom(Atom::Symbol("ok".into()))]))
            }
            _ => Err(malformed()),
        }
    }

    fn query_guest<T: DeserializeOwned>(
        &self,
        export: &str,
        input: &impl Serialize,
    ) -> Result<T, InspectionError> {
        if self.module.get_export(export).is_none() {
            return Err(Unsupported);
        }
        let mut buffer = vec![0u8; MAX_REQUEST];
        let bytes = postcard::to_slice(input, &mut buffer).map_err(|_| RequestTooLarge)?;
        let (mut store, instance, memory) = self.prepare(bytes).map_err(InspectionError::Trap)?;
        let func = instance
            .get_typed_func::<(), u64>(&store, export)
            .map_err(|_| MalformedReply)?;
        let result = func
            .call(&mut store, ())
            .map_err(|e| InspectionError::Trap(trap(e)))?;
        let len = (result >> 32) as usize;
        let start = result as u32 as usize;
        if !(1..=MAX_REPLY).contains(&len) {
            return Err(MalformedReply);
        }
        let end = start.checked_add(len).ok_or(MalformedReply)?;
        let bytes = memory.data(&store).get(start..end).ok_or(MalformedReply)?;
        let (reply, []) =
            postcard::take_from_bytes::<Result<T, String>>(bytes).map_err(|_| MalformedReply)?
        else {
            return Err(MalformedReply);
        };
        reply.map_err(Diagnostic)
    }
}
