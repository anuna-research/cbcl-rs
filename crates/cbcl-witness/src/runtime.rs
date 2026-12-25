//! Encode the resolved policy inputs without exposing the evidence store
//! to the guest or the interpreter.
use super::*;
use cbcl_witness_wasm::{Trap, MAX_REQUEST};
use serde::{Serialize, Serializer};

pub(super) fn execute(
    module: &LanguageModule,
    lang: &Language<'_>,
    request: Option<&LanguageCheck<'_>>,
    trace: &mut Trace,
) -> Verdict {
    let call = if let Some(r) = request {
        let evidence = match r
            .attachment
            .map(|x| r.objects.resolve(x, trace))
            .transpose()
        {
            Ok(value) => value,
            Err(v) => return v,
        };
        Some((&r.bindings, &r.inputs, r.statement, r.subject, evidence))
    } else {
        None
    };
    // The slice writer stops at the ABI limit even for a large snapshot.
    // Encode borrowed inputs in the field order of abi::Request.
    let data = (
        lang.name,
        lang.declarations,
        lang.goal,
        lang.scope,
        Sequence(lang.input_names()),
        call,
    );
    let mut buffer = vec![0; MAX_REQUEST];
    // V2 appends the envelope signer independently of any quantified subject
    // or predicate arguments. V1 input bytes and pins stay unchanged.
    let encoded = if module.uses_signer() {
        postcard::to_slice(&(data, request.map(|r| r.signer)), &mut buffer)
    } else {
        postcard::to_slice(&data, &mut buffer)
    };
    let Ok(bytes) = encoded else {
        return trace.invalid("encoded adapter request exceeds the ABI limit");
    };
    let (value, reason) = match module.run(bytes, lang.fuel) {
        Ok(output) => output,
        Err(Trap::FuelExhausted(fuel)) => {
            return trace.note(Invalid, || Reason::FuelExhausted(fuel))
        }
        Err(Trap::Execution) => return trace.note(Invalid, || Reason::Trap),
    };
    let verdict = match value {
        2 => return Valid,
        1 if request.is_some() => Unknown,
        0 => Invalid,
        1 => return trace.invalid("adapter did not validate the declaration"),
        _ => return trace.note(Invalid, || Reason::InvalidReturn),
    };
    trace.note(verdict, || {
        if let Some((code, message)) = reason {
            Reason::Adapter { code, message }
        } else if verdict == Unknown {
            Reason::Inconclusive
        } else {
            Reason::Rejected
        }
    })
}

struct Sequence<I>(I);
impl<I: Iterator + Clone> Serialize for Sequence<I>
where
    I::Item: Serialize,
{
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.clone())
    }
}

impl Serialize for SetInput<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Literal(atoms) => {
                serializer.serialize_newtype_variant("Input", 0, "Literal", atoms)
            }
            Self::Snapshot(set) => serializer.serialize_newtype_variant(
                "Input",
                1,
                "Snapshot",
                &(set.element_type(), Sequence(set.members.values())),
            ),
        }
    }
}
