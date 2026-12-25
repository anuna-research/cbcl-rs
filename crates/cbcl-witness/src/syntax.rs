//! Finite structural witness recogniser. See LeanCbcl/WitnessSyntax.lean for
//! the productions and WitnessRefinement.lean for the table simulation.
//! Run only after the caller has bounded the input tree. Name resolution,
//! pin validation, predicate arity and scope checks stay in program.rs.
use cbcl_core::sexpr::{Atom, SExpr};

// The table has one row per reachable sibling state. Each row contains
// the acceptance mask, 28 atom transitions, 82 list transitions and LF.
// State zero starts each list. Printable ASCII encodes a cell as 33 + n.
const HEADS: [&str; 24] = include!("heads.in");
const ATOMS: usize = HEADS.len() + 4;
const STATES: usize = 82;
const WIDTH: usize = 1 + ATOMS + STATES + 1;
const TABLE: &[u8; STATES * WIDTH] = include_bytes!("grammar.table");

fn cell(state: usize, column: usize) -> usize {
    usize::from(TABLE[state * WIDTH + column] - 33)
}

pub(super) fn reserved(name: &str) -> bool {
    HEADS.contains(&name)
}

fn tag(a: &Atom) -> usize {
    match a {
        Atom::Num(_) | Atom::Float(_) | Atom::Decimal(_) | Atom::Bool(_) => 0,
        Atom::Str(_) => 1,
        Atom::Keyword(_) => 2,
        Atom::Symbol(name) => HEADS.iter().position(|s| *s == name).map_or(3, |i| 4 + i),
    }
}

fn tree(state: usize, x: &SExpr) -> usize {
    let column = match x {
        SExpr::Atom(a) => 1 + tag(a),
        SExpr::List(children) => 1 + ATOMS + children.iter().fold(0, tree),
    };
    cell(state, column)
}

pub(super) fn declaration(x: &SExpr) -> bool {
    cell(tree(0, x), 0) & 1 != 0
}

pub(super) fn evidence(x: &SExpr) -> bool {
    cell(tree(0, x), 0) & 4 != 0
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    fn representatives() -> Vec<SExpr> {
        let mut atoms = vec![
            SExpr::Atom(Atom::Num(-1)),
            SExpr::Atom(Atom::Str("cast".into())),
            SExpr::Atom(Atom::Keyword("cast".into())),
            SExpr::Atom(Atom::Symbol("@sender".into())),
        ];
        atoms.extend(HEADS.map(|s| SExpr::Atom(Atom::Symbol(s.into()))));
        atoms
    }

    // Build a concrete forest for every state, including rejected syntax.
    // Follow expected columns directly, independently of tree() and tag().
    fn forests(atoms: &[SExpr]) -> Vec<Vec<SExpr>> {
        let mut words = vec![None; STATES];
        words[0] = Some(Vec::new());
        loop {
            let mut changed = false;
            for i in 0..STATES {
                let Some(parent) = words[i].clone() else {
                    continue;
                };
                for k in 0..ATOMS + STATES {
                    let next = cell(i, 1 + k);
                    if words[next].is_some() {
                        continue;
                    }
                    let child = if k < ATOMS {
                        atoms[k].clone()
                    } else if let Some(xs) = &words[k - ATOMS] {
                        SExpr::List(xs.clone())
                    } else {
                        continue;
                    };
                    let mut prefix = parent.clone();
                    prefix.push(child);
                    words[next] = Some(prefix);
                    changed = true;
                }
            }
            if !changed {
                return words.into_iter().map(Option::unwrap).collect();
            }
        }
    }

    #[test]
    fn every_certified_transition_is_exercised_by_real_expressions() {
        let atoms = representatives();
        assert_eq!(tag(&Atom::Bool(true)), 0);
        assert_eq!(tag(&Atom::Symbol("witness-extra".into())), 3);
        assert_eq!(tag(&Atom::Symbol("x".repeat(4096))), 3);
        let words = forests(&atoms);
        let mut children = atoms;
        children.extend(words.iter().cloned().map(SExpr::List));
        for (i, prefix) in words.iter().enumerate() {
            let state = prefix.iter().fold(0, tree);
            assert_eq!(state, i);
            for (j, x) in children.iter().enumerate() {
                let expected = cell(i, 1 + j);
                assert!(expected < STATES);
                assert_eq!(tree(state, x), expected, "state {i} child {j}");
                if i == 0 {
                    assert_eq!(declaration(x), cell(expected, 0) & 1 != 0);
                    assert_eq!(evidence(x), cell(expected, 0) & 4 != 0);
                }
            }
        }
    }

    #[test]
    #[ignore = "requires lake build in lean-cbcl"]
    fn transition_bytes_match_lean_grammar() {
        let run = std::process::Command::new("lake")
            .args(["env", "lean", "--run", "WitnessTables.lean"])
            .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(run.stdout.as_slice(), TABLE);
    }
}
