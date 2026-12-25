use cbcl_witness::coordination::{CertificationPlan, Input, Report, ScopePlan, Selector, Subject};
use clap::Subcommand;

#[derive(Subcommand)]
pub(super) enum Analysis {
    /// Infer evidence minima, predecessor choices and resource requirements
    Coordination {
        /// One definition or (dialects ...) bundle, defaults to stdin
        input: Option<String>,
        /// Instance roster for quorum-budget, for example @a,@b,@c,@d
        #[arg(long, value_delimiter = ',')]
        validators: Option<Vec<String>>,
        /// Emit the full report, including minimal alternatives and pins
        #[arg(long)]
        json: bool,
    },
}

impl Analysis {
    pub(super) fn run(self) -> i32 {
        let Self::Coordination {
            input,
            validators,
            json,
        } = self;
        let text = super::read_input(input);
        match cbcl_parser::analyse_coordination(&text, validators.as_deref()) {
            Ok(report) => {
                if json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report).expect("serializable report")
                    );
                } else {
                    display(&report);
                }
                0
            }
            Err(e) => {
                eprintln!("coordination analysis failed: {e}");
                1
            }
        }
    }
}

fn describe(input: &Input) -> String {
    match input {
        Input::Check { index, verifier } => {
            format!("{} #{index}", verifier.as_deref().unwrap_or("local test"))
        }
        Input::Root { alias, dialect } => format!("root {alias} under {dialect}"),
        Input::Snapshot { pin } => format!("snapshot {pin}"),
        Input::Projection { alias, field, cut } => {
            let at = match cut {
                Selector::Pin(pin) => pin.clone(),
                Selector::Content(key) => format!("(content :{key})"),
            };
            format!("historical {alias}.{field} at {at}")
        }
        Input::Presentation { verifier, subject } => {
            let who = match subject {
                Subject::Sender => "sender",
                Subject::Cast => "each participant",
                Subject::Role(role) => role,
            };
            format!("{verifier} proof from {who}")
        }
    }
}

fn scope(plan: &ScopePlan) {
    println!("  witness      {:?}", plan.requirement);
    if let Some(e) = &plan.evidence {
        match e.minimum_success {
            None => println!("  no positive support"),
            Some(n) => {
                println!(
                    "  evidence     {n} minimum for success, {} for a complete decision",
                    e.decision.len()
                );
                for &id in &e.decision {
                    println!("    [{}] {}", id, describe(&e.atoms[id]));
                }
                if e.alternatives.len() > 1 {
                    for row in &e.alternatives {
                        let checks: Vec<_> = row
                            .iter()
                            .map(|&id| {
                                if e.atoms[id].local() {
                                    describe(&e.atoms[id])
                                } else {
                                    format!("[{id}]")
                                }
                            })
                            .collect();
                        println!("    option     {}", checks.join(" + "));
                    }
                }
            }
        }
    }
    for reason in &plan.unknown {
        println!("  unknown      {reason}");
    }
}

fn display(report: &Report) {
    println!("{}  {}", report.dialect, report.pin);
    println!("Evidence counts distinct declared inputs. Local checks are free.");
    for (name, module) in &report.verifiers {
        println!(
            "  verifier {name} uses {} with fuel {} under {}",
            module.adapter, module.fuel, module.semantics
        );
    }
    if let Some(cast) = &report.cast {
        println!("\ncast (once)");
        scope(cast);
    }
    for (name, act) in &report.acts {
        println!("\nact {name}");
        for (step, direct) in &act.predecessors {
            let options: Vec<_> = direct
                .alternatives
                .iter()
                .map(|verbs| {
                    if verbs.is_empty() {
                        "begin".into()
                    } else {
                        verbs.join(" + ")
                    }
                })
                .collect();
            if let Some(min) = direct.minimum_types {
                println!(
                    "  {step} after {} (minimum {min} predecessor types)",
                    options.join(" or ")
                );
            } else {
                println!("  {step} has no direct predecessor pattern");
            }
            for (verb, role) in &direct.indexed_senders {
                println!("  fan-in       {verb} from every {role} (count depends on the cast)");
            }
        }
        scope(&act.witness);
        for r in &act.resources {
            println!(
                "  {}         {} :{} ({:?})",
                r.field, r.effect, r.amount, r.ownership
            );
            match r.certification {
                CertificationPlan::HostGate => {
                    println!("  issuance     durable nonforking host gate per account")
                }
                CertificationPlan::InstanceRoster => {
                    println!("  unknown      instance roster needed for quorum 2f+1 of 3f+1")
                }
                CertificationPlan::Quorum {
                    validators,
                    faults,
                    signatures,
                    needs_roster,
                } => {
                    let suffix = if needs_roster {
                        ", instance roster required"
                    } else {
                        ""
                    };
                    println!("  quorum       {signatures} of {validators} per certificate (f={faults}{suffix})");
                }
            }
        }
        for field in &act.freezes {
            println!("  freeze       {field} at causal cut");
        }
    }
    for (name, field) in &report.state.fields {
        println!("\nfield {name}   {} ({})", field.rule, field.mode);
        if let Some((verb, policy)) = &field.freeze {
            println!("  cut          {verb} ({policy})");
        }
    }
    for (name, test) in &report.state.thresholds {
        println!("threshold {name}   {test}");
    }
    for (verb, tests) in &report.state.domains {
        println!("domain {verb}   {}", tests.join(" and "));
    }
}
