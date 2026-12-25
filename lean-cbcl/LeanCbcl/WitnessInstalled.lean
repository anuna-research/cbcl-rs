import LeanCbcl.WitnessRefinement

/-!
# Witness syntax under finite dialect installation

One stack handles ordinary installed messages and the witness syntax nested
inside them. Each completed list has both a witness summary and installed
message verdicts for all scopes. This product is constructed at the level of
synchronised forest summaries. No closure under arbitrary DCFL intersection
is assumed. The same finite scalar lexer is used with additional exact names.
-/
set_option autoImplicit false
namespace CBCL.WitnessSyntax.Installed
open FormalLanguage InstalledSyntax

/-- Extra exact spellings for the lexer only. The message grammar consults
the original environment exclusively for custom verbs and dialect names. -/
def lexicon (ds : List Dialect) : List Dialect :=
  { baseDialect with
    name := "dialect"
    performatives := ⟨"signer", [], .list []⟩ :: heads.map (fun p => ⟨p.1, [], .list []⟩) } :: ds

/-- Three fresh codes distinguish evidence, dialect pins and the reserved signer. -/
abbrev size (ds : List Dialect) := (symbolTable (lexicon ds)).length + 7 + 3

private def special {ds : List Dialect} (s : Raw.State (lexicon ds))
    (a : Raw.AtomCode (lexicon ds)) : Fin (size ds) :=
  let exactName (k : String) := (List.finRange (Raw.names (lexicon ds)).length).any
    (fun i => Raw.nameMatches s i && (Raw.names (lexicon ds))[i] == k)
  if s.mode == 5 && exactName "witness" then 0
  else if s.mode == 5 && exactName "dialect" then 1
  else if s.mode == 5 && exactName "signer" then 2
  else a.succ.succ.succ

/-- Relabel completed keywords without changing token boundaries or rejection. -/
def lexer (ds : List Dialect) : FiniteLexer 0x10f800 (size ds) (Raw.State (lexicon ds)) where
  initial := Raw.initial (lexicon ds)
  step s c := (Raw.step (lexicon ds) s c).map fun (t, a, d) =>
    (t, a.map (special s), d)
  finish s := (Raw.finish (lexicon ds) s).map (Option.map (special s))

/-- A single finite classification supplies both syntax components. -/
structure Letter (n : Nat) where
  /-- Installed-name and recipient facts. -/
  info : AtomClass n
  /-- Structural witness class. -/
  tag : Tag
  /-- Head of a role wrapper. -/
  roles : Bool := false
  /-- The evidence keyword in a parameter position. -/
  witness : Bool := false
  /-- The dialect keyword in a role wrapper. -/
  pin : Bool := false
  /-- Reject this name only when a simple message expects a key. -/
  signer : Bool := false

/-- Exact-name classification uses the stored lexicon only to recover the
spelling. A lexical entry cannot grant permission to invoke a verb. -/
def letter (ds : List Dialect) (code : Fin (size ds)) : Letter ds.length :=
  if code.val < 3 then
    { info := InstalledSyntax.classify ds (.keyword "witness"), tag := .keyword,
      witness := code.val == 0, pin := code.val == 1, signer := code.val == 2 }
  else if h : code.val - 3 < 7 then
    let i := code.val - 3
    { info := decodeAtom ds ⟨i, by unfold i; omega⟩,
      tag := if i == 0 then .scalar else if i == 1 then .text else
          if i < 5 then .keyword else .symbol }
  else
    let name := (symbolTable (lexicon ds))[code.val - 10]'(by
      have lim := code.isLt
      unfold size at lim
      omega)
    { info := InstalledSyntax.classify ds (.symbol name),
      tag := WitnessSyntax.classify (.symbol name), roles := name == "with-roles" }

/-- Mode 0 is the ordinary grammar. Modes 1 and 2 await and remember a
simple act's evidence. Mode 3 is failure. Modes 4 through 10 implement
the role wrapper with optional pin and evidence before the inner message. -/
abbrev Mode := Fin 11

private def advanceMode {n : Nat} (m : Mode) (s : Accumulator n) (x : Value n)
    (roleHead proof pin signer data : Bool) : Mode :=
  if s.count == 0 then if roleHead then 4 else 0
  else if s.head.tag == 1 then
    if s.pending == 0 && signer then 3
    else if m == 1 then if data then 2 else 3
    else if s.pending == 0 && proof then if m == 0 then 1 else 3
    else m
  else match m.val with
    | 0 => 0
    | 4 => if x.isList then 5 else 3
    | 5 => if pin then 6 else if x.isList then 10 else 3
    | 6 => if x.info.symStr then 7 else 3
    | 7 => if proof then 8 else if x.isList then 10 else 3
    | 8 => if data then 9 else 3
    | 9 => if x.isList then 10 else 3
    | _ => 3

/-- Both components advance on exactly the same child boundary. -/
abbrev Combined (n : Nat) := Accumulator n × Frame × Mode

/-- Each additional stack symbol is finite, even for unbounded nesting. -/
def codec (n : Nat) := (Accumulator.codec n).product (frames.product (FiniteCodec.fin 10))

private def consume {n : Nat} (p : Combined n) (x : Value n) (c : Child)
    (roleHead proof pin signer : Bool) : Combined n :=
  (appendValue p.1 x, advance p.2.1 c,
    advanceMode p.2.2 p.1 x roleHead proof pin signer (accept .evidence (advance start c)))

private def finish {n : Nat} (s : Combined n) : Value n :=
  let v := listValue s.1
  { v with messages := fun scope =>
    (s.2.2 == 0 || s.2.2 == 2 || s.2.2 == 10) && v.messages scope }

/-- Use no entry to recognise a complete installed message. A specified
entry recognises one isolated witness declaration, obligation or attachment. -/
def combined (ds : List Dialect) (entry : Option Entry) :
    SummaryGrammar (Fin (size ds)) (Combined ds.length) where
  empty := (InstalledSyntax.empty ds.length, start, 0)
  atom p i :=
    let a := letter ds i
    consume p (atomValue a.info) (.atom a.tag) a.roles a.witness a.pin a.signer
  list p child := consume p (finish child) (.node child.2.1) false false false false
  accept p := match entry with
    | none => p.1.count == 1 && p.1.singleton 0
    | some e => accept e p.2.1

/-- Complete set of finite token classes after lexical relabelling. -/
def alphabet (ds : List Dialect) : FiniteCodec (Fin (size ds)) :=
  FiniteCodec.fin ((symbolTable (lexicon ds)).length + 9)

/-- Independently of machine execution, a word must lex successfully and
encode a forest accepted by the two typed components. -/
def language (ds : List Dialect) (entry : Option Entry) (w : List Raw.ScalarCode) : Prop :=
  ∃ ts, (lexer ds).lex w = some ts ∧ (combined ds entry).language (alphabet ds) ts

/-- Token-level certificate over all words, with a single pushdown stack. -/
def tokenDCFL (ds : List Dialect) (entry : Option Entry) :
    IsRealtimeDCFL ((combined ds entry).language (alphabet ds)) :=
  (combined ds entry).isRealtimeDCFL (alphabet ds) (codec ds.length)

/-- Every finite environment yields a real-time DPDA over raw Unicode scalars. -/
def environmentDCFL (ds : List Dialect) (entry : Option Entry) :
    IsRealtimeDCFL (language ds entry) := by
  let a := (combined ds entry).compile (alphabet ds) (codec ds.length)
  let m := (lexer ds).isRealtimeDCFL (Raw.State.codec (lexicon ds)) a
  refine ⟨m.stateSize, m.stackSize, m.machine, fun w => ?_⟩
  rw [m.correct]
  simp only [FiniteLexer.language, language, a, SummaryGrammar.language_eq]

/-- Freshness, name binding and verifier availability may restrict the
installation policy. No bound on installation count is required. -/
def acceptedInstallationDCFL {policy : Agent → Dialect → Prop} {a b : Agent}
    {ds : List Dialect} (h : AcceptedInstalls policy a ds b) (entry : Option Entry) :
    IsRealtimeDCFL (language b.dialects entry) := by
  rw [h.result]
  exact environmentDCFL _ entry

/-- The SPEC-018 dialect carries the installed names. Keep the actual
witness declarations beside it as a separate syntax component. -/
structure Package where
  /-- The part that extends the name environment. -/
  dialect : Dialect
  /-- All set, predicate, language and witness clauses in source order. -/
  clauses : List SExpr

/-- An installation sequence with a pluggable structural recogniser.
The same independent host policy handles binding, budgets and freshness. -/
inductive Installs (recognise : SExpr → Bool) (policy : Agent → Package → Prop) :
    Agent → List Package → Agent → Prop
  | nil (a) : Installs recognise policy a [] a
  | cons {a b pkg rest} : (∀ x ∈ pkg.clauses, recognise x = true) →
      policy a pkg → Installs recognise policy (a.installDialect pkg.dialect) rest b →
      Installs recognise policy a (pkg :: rest) b

/-- The Rust declaration entry at the typed tree boundary. -/
def nativeClause (x : SExpr) : Bool := Native.accepts .declaration (Native.tree 0 x)

/-- The finite pushdown machine on the encoded declaration. -/
def parsedClause (x : SExpr) : Bool :=
  (witnessGrammarDCFL .declaration).machine.accepts (SyntaxTree.encode (tokens x))

/-- Replacing the structural gate by the certified table preserves both
acceptance and rejection for whole sequences under the same policy. -/
theorem installation_equivalence (policy : Agent → Package → Prop)
    (a : Agent) (ps : List Package) (b : Agent) :
    Installs nativeClause policy a ps b ↔ Installs parsedClause policy a ps b := by
  have same : nativeClause = parsedClause := funext (Native.check_correct .declaration)
  rw [same]

/-- The projection preserves every installed dialect and its order. -/
theorem installation_projection {policy : Agent → Package → Prop} {a b : Agent}
    {ps : List Package} (h : Installs nativeClause policy a ps b) :
    AcceptedInstalls (fun ag d => ∃ pkg, pkg.dialect = d ∧ policy ag pkg)
      a (ps.map Package.dialect) b := by
  induction h with
  | nil a => exact .nil a
  | cons _ allowed _ ih => exact .cons ⟨_,rfl,allowed⟩ ih

/-- Each accepted package extends a finite name environment. The grammar
certificate holds after any finite sequence of witness-bearing packages. -/
def witnessInstallationDCFL {policy : Agent → Package → Prop} {a b : Agent}
    {ps : List Package} (h : Installs nativeClause policy a ps b) (entry : Option Entry) :
    IsRealtimeDCFL (language b.dialects entry) :=
  acceptedInstallationDCFL (installation_projection h) entry

/-- Execute the reference lexer and tree grammar, avoiding huge encoded
control state numbers in tests and parity checks. -/
def check (ds : List Dialect) (entry : Option Entry) (source : String) : Bool :=
  ((lexer ds).lex (Raw.encode source)).any fun ts =>
    match ForestDecoder.run (some ([], [])) ts with
    | some (xs, []) =>
      (combined ds entry).accept ((combined ds entry).forest (alphabet ds) xs
        (combined ds entry).empty)
    | _ => false

/-- The checker rejects precisely the malformed, incomplete and
out-of-grammar words rejected by the real-time pushdown machine. -/
theorem check_correct (ds : List Dialect) (entry : Option Entry) (source : String) :
    check ds entry source = true ↔
      (environmentDCFL ds entry).machine.accepts (Raw.encode source) = true := by
  rw [(environmentDCFL ds entry).correct]
  unfold language check
  constructor
  · intro h
    generalize lexed : (lexer ds).lex (Raw.encode source) = result at h
    cases result with
    | none => contradiction
    | some ts =>
      rw [Option.any_some] at h
      have ok := h
      refine ⟨ts,rfl,?_⟩
      split at ok
      · rename_i xs decoded
        have enc := ForestDecoder.run_encodedPrefix ([], []) (xs, []) ts decoded
        simp only [ForestDecoder.encodedPrefix, SyntaxTree.encodeForest_nil, List.nil_append] at enc
        exact ⟨xs,enc,ok⟩
      · contradiction
  · rintro ⟨ts,lexed,xs,rfl,ok⟩
    rw [lexed]
    simp only [Option.any_some, ForestDecoder.run_forest, List.nil_append]
    exact ok

/-- Forget installed-name information when a component is read only as evidence. -/
def erase (ds : List Dialect) : SyntaxTree (size ds) → SyntaxTree Tag.codec.size
  | .atom a => .atom (Tag.codec.encode (letter ds a).tag)
  | .node xs => .node (xs.map (erase ds))

mutual
 theorem erase_tree (ds : List Dialect) (entry : Option Entry) (e : Entry)
    (x : SyntaxTree (size ds)) (s : Combined ds.length) :
    ((combined ds entry).tree (alphabet ds) s x).2.1 =
      (grammar e).tree Tag.codec s.2.1 (erase ds x) := by
  cases x with
  | atom a =>
    simp only [SummaryGrammar.tree, erase, Tag.codec.decode_encode]
    rfl
  | node xs =>
    simp only [SummaryGrammar.tree, erase]
    change advance s.2.1 (.node
      (((combined ds entry).forest (alphabet ds) xs (combined ds entry).empty).2.1)) = _
    rw [erase_forest ds entry e]
    rfl
 termination_by sizeOf x

 theorem erase_forest (ds : List Dialect) (entry : Option Entry) (e : Entry)
    (xs : List (SyntaxTree (size ds))) (s : Combined ds.length) :
    ((combined ds entry).forest (alphabet ds) xs s).2.1 =
      (grammar e).forest Tag.codec (xs.map (erase ds)) s.2.1 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [SummaryGrammar.forest, List.map_cons]
    rw [erase_forest ds entry e, erase_tree ds entry e]
 termination_by sizeOf xs
end

/-- If both front ends supply the same classified forest, the raw-word
recogniser and production table have the same result. Lexical agreement is
an explicit premise, including for numeric types outside SPEC-018. -/
theorem raw_table_equivalence (ds : List Dialect) (e : Entry) (source : String)
    (xs : List (SyntaxTree (size ds))) (parsed : List SExpr)
    (lexed : (lexer ds).lex (Raw.encode source) = some (SyntaxTree.encodeForest xs))
    (same : xs.map (erase ds) = parsed.map tokens) :
    check ds (some e) source = Native.accepts e (Native.forest 0 parsed) := by
  unfold check
  rw [lexed]
  simp only [Option.any_some, ForestDecoder.run_forest, List.nil_append]
  rw [Native.accepts_correct, Native.forest_correct e 0 parsed, Native.initial_correct]
  change accept e (((combined ds (some e)).forest (alphabet ds) xs
    (combined ds (some e)).empty).2.1) = _
  rw [erase_forest ds (some e) e, same]
  rfl

end CBCL.WitnessSyntax.Installed
