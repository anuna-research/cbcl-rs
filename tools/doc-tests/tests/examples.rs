//! Exercise the Markdown itself. Fragments run inside a dialect that supplies
//! their surrounding declarations. Unknown executable fences fail the test.
use cbcl_core::{dialect::Dialect, sexpr::SExpr};
use cbcl_parser::{parse, parse_and_install_dialect, parse_message};
use cbcl_vc::{Researcher, PROFILE, SAME_KEY_PROFILE};
use std::{fs, path::Path, process::Command};

const TREASURY: &str = include_str!("../../../crates/cbcl-spindle/examples/treasury.cbcl");
const ROUTES: &str =
    include_str!("../../../crates/cbcl-parser/examples/proof_carrying_act/shortest-path.cbcl");
const JOURNAL: &str = include_str!("../../../crates/cbcl-vc/examples/credentialed-review.cbcl");
const PEER: &str = include_str!("../../../crates/cbcl-vc/examples/peer-review.cbcl");
const COIN: &str = include_str!("../../../dialects/example-coin.cbcl");

fn read(source: &str) -> SExpr {
    parse(source).unwrap_or_else(|e| panic!("{e}\n{source}"))
}

fn install(source: &str) -> Dialect {
    let registry =
        parse_and_install_dialect(&read(source)).unwrap_or_else(|e| panic!("{e}\n{source}"));
    registry.get(1).unwrap().clone()
}

fn with_clause(dialect: &str, start: &str, clause: &str) -> String {
    let (prefix, _) = dialect.split_once(start).unwrap();
    format!("{prefix}{clause}\n)")
}

// Exercise both the standalone inspection forms and the quoted CLI arguments.
fn inspect(line: &str) {
    let (module, source, target) = match line.split_whitespace().nth(1) {
        Some("spindle") => (cbcl_spindle::module(), TREASURY, Some("mint")),
        Some(PROFILE) => (Researcher::module(PROFILE).unwrap(), PEER, None),
        Some(SAME_KEY_PROFILE) => (
            Researcher::module(SAME_KEY_PROFILE).unwrap(),
            JOURNAL,
            Some("review"),
        ),
        _ => panic!("unknown inspection: {line}"),
    };
    let reply = module
        .inspect(&install(source), target, &read(line))
        .unwrap();
    if line.ends_with("(check))") {
        assert_eq!(reply.to_string(), "(ok)");
    }
}

fn witness(body: &str) {
    if body.starts_with("(lang ") {
        body.lines().for_each(inspect);
    } else if body.starts_with("(define treasury ") && body.contains("(lang cbcl ") {
        let source = include_str!("../../../crates/cbcl-thread/examples/treasury.cbcl");
        assert_eq!(read(body), read(source));
        cbcl_thread::module()
            .check(&install(body), Some("mint"))
            .unwrap();
    } else if body.starts_with("(define journal ") && body.contains("(lang spindle") {
        let source = include_str!("../../../crates/cbcl-vc/examples/composed-review.cbcl");
        assert_eq!(read(body), read(source));
        let d = install(body);
        for module in [
            cbcl_spindle::module(),
            Researcher::module(SAME_KEY_PROFILE).unwrap(),
        ] {
            module.check(&d, Some("review")).unwrap();
        }
    } else if body.starts_with("(witness publish-result") {
        let source = with_clause(ROUTES, "(witness", body);
        assert_eq!(read(&source), read(ROUTES));
        install(&source);
    } else if body.starts_with("(verify") {
        let prefix = TREASURY.split_once("(verify").unwrap().0;
        cbcl_spindle::module()
            .check(&install(&format!("{prefix}{body})))")), Some("mint"))
            .unwrap();
    } else if body.starts_with("(witness mint") {
        let source = with_clause(TREASURY, "(witness", body);
        assert_eq!(read(&source), read(TREASURY));
        cbcl_spindle::module()
            .check(&install(&source), Some("mint"))
            .unwrap();
    } else {
        let (profile, example, target) = if body.starts_with("(define journal ") {
            (SAME_KEY_PROFILE, JOURNAL, Some("review"))
        } else {
            (PROFILE, PEER, None)
        };
        assert_eq!(read(body), read(example));
        Researcher::module(profile)
            .unwrap()
            .check(&install(body), target)
            .unwrap();
    }
}

fn counter(body: &str) {
    let source = if body.starts_with("(ceiling") {
        let capped = include_str!("../../../dialects/example-capped-coin.cbcl");
        let prefix = capped.split_once("(ceiling").unwrap().0;
        let tail = capped.split_once("(initial-rights").unwrap().1;
        format!("{prefix}{body}\n(initial-rights{tail}")
    } else if body.starts_with("(certification") {
        COIN.replace("(floor 0)", &format!("(floor 0) {body}"))
    } else if body.contains("(ownership collective)") {
        with_clause(
            include_str!("../../../dialects/example-collective-tickets.cbcl"),
            "(state",
            body,
        )
    } else {
        with_clause(COIN, "(state", body)
    };
    install(&source);
}

// The shorter state and type examples deliberately omit the verb declarations.
fn fragment(body: &str) {
    let source = "(define example (cbcl) @team
    (roles (chair (* reviewer)))
    (extend open (to) :from chair :to reviewer (tell to))
    (extend approve (to) :from reviewer :to chair (tell to))
    (extend close (to) :from chair :to reviewer (tell to))
    (extend respond (to) :from reviewer :to chair (tell to))
    (extend vote (to) :from reviewer :to chair (tell to))
    (extend mark (to) :from reviewer :to chair (tell to))
    (extend write (to) :from reviewer :to chair (tell to))
    (extend quote (to) :from reviewer :to chair (tell to))
    (shape open (require :title string) (require :targets list))
    (shape approve (require :target string))
    (shape respond (require :answer string) (require :participant string))
    (shape vote (require :answer string))
    (shape mark (require :phase string))
    (protocol (then begin open) (then open approve) (then open close)
      (then open mark) (then open respond) (then open vote) (then open write) (then open quote))";
    if body.starts_with("(freeze ") {
        // The three spelling alternatives refer to the same field.
        for alternative in body.lines() {
            install(&format!(
                "{source}(state (sealed-approvals (count approve)) {alternative}\n))"
            ));
        }
        return;
    }
    let clause = if body.starts_with("(threshold ") {
        format!("(state (approvals (count approve)) {body})")
    } else if body.starts_with("(state ")
        || body.starts_with("(state\n")
        || body.starts_with("(shape ")
        || body.starts_with("(type ")
    {
        body.to_string()
    } else {
        format!("(state {body})")
    };
    install(&format!("{source}{clause})"));
}

fn cbcl(page: &str, body: &str) {
    match page {
        "witnesses" | "cbcl-spindle" => witness(body),
        "bounded-counter" => counter(body),
        _ if body.starts_with("(witness ") => witness(body),
        _ if body.starts_with("(define ") || body.starts_with("; Bounded-counter") => {
            install(body);
            if page == "dialects" {
                assert_eq!(read(body), read(include_str!("../lunch-vote.cbcl")));
            }
        }
        "wire" | "syntax" | "messages" | "example-coin" => {
            parse_message(&read(body)).unwrap();
        }
        "lunch-vote" => {
            let poll = include_str!("../lunch-vote.cbcl");
            let prefix = poll.rsplit_once("(domain vote").unwrap().0;
            let source = format!("{prefix}{body}))");
            assert_eq!(read(&source), read(poll));
            install(&source);
        }
        _ => fragment(body),
    }
}

fn check(path: &Path) {
    let page = if path.ends_with("README.md") {
        path.parent().unwrap().file_name().unwrap_or_default()
    } else {
        path.file_stem().unwrap()
    };
    let page = page.to_str().unwrap();
    let text = fs::read_to_string(path).unwrap();
    for block in text.split("```").skip(1).step_by(2) {
        let (lang, body) = block.split_once('\n').unwrap();
        let body = body.trim();
        eprintln!(
            "{} {lang} {}",
            path.display(),
            body.lines().next().unwrap_or_default()
        );
        match lang {
            "cbcl" | "lisp" | "scheme" => cbcl(page, body),
            "json" => {
                serde_json::from_str::<serde_json::Value>(body).unwrap();
            }
            "sh" | "bash" => {
                for argument in body.split('\'').skip(1).step_by(2) {
                    if argument.starts_with("(lang ") {
                        inspect(argument);
                    }
                }
                assert!(Command::new(lang)
                    .args(["-n", "-c", body])
                    .status()
                    .unwrap()
                    .success());
            }
            // Rustdoc and the SDK suite run the language-specific examples.
            "rust" | "js" | "html" | "text" | "bibtex" => {}
            other => panic!("unexpected {other} example"),
        }
    }
}

#[test]
fn published_examples() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    check(&root.join("README.md"));
    check(&root.join("crates/cbcl-core/ADMISSION.md"));
    for dir in ["guide", "concepts", "reference", "tutorials", "reviews", ""] {
        for entry in fs::read_dir(root.join("docs").join(dir)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "md") && !path.is_symlink() {
                check(&path);
            }
        }
    }
    for entry in fs::read_dir(root.join("crates")).unwrap() {
        let path = entry.unwrap().path().join("README.md");
        if path.exists() {
            check(&path);
        }
    }
}

#[test]
fn documented_parameters_match_the_guest_functions() {
    for doc in [
        include_str!("../../../docs/reference/witnesses.md"),
        include_str!("../../../crates/cbcl-witness-wasm/README.md"),
    ] {
        for guest in [
            include_str!("../../../crates/cbcl-vc/guest/src/lib.rs"),
            include_str!("../../../crates/cbcl-vc/guest/examples/same_key.rs"),
        ] {
            for operation in ["describe", "check", "verify"] {
                let signature = guest
                    .split_once(&format!("pub fn {operation}"))
                    .unwrap()
                    .1
                    .split_once('{')
                    .unwrap()
                    .0
                    .trim();
                assert!(
                    doc.contains(&format!("`{operation}{signature}`")),
                    "{operation}{signature}"
                );
            }
        }
    }
}
