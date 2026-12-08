import Law.Core.Governance

namespace Legislation

/- § 81-405 “The member owes the AIC fiduciary duties of loyalty and care”;
   § 81-406(a) “The member may receive a distribution before dissolution.”
   Each atom identifies an actor, a counterparty and an action. A position
   gives a complete assignment over the vocabulary chosen by the drafter. -/
inductive Operator | agency | obligation | permission | power deriving DecidableEq, Repr
structure Atom (P A : Type) where
  op : Operator
  actor : P
  counterparty : P
  action : A
  positive : Bool := true
  deriving DecidableEq, Repr

abbrev Position (P A : Type) := List (Atom P A × Bool)
def assignments {α} : List α → List (List (α × Bool))
  | [] => [[]]
  | a :: tail => (assignments tail).flatMap fun xs => [(a, true) :: xs, (a, false) :: xs]

def positions {α} [DecidableEq α] (atoms : List α) (consistent : List (α × Bool) → Bool) :=
  (assignments atoms.eraseDups).filter consistent

def Position.holds {P A} [DecidableEq P] [DecidableEq A] (v : Position P A)
    (a : Atom P A) : Option Bool := (v.find? (fun entry => decide (entry.1 = a))).map Prod.snd

/- § 81-407(a) “may not make a distribution”. The standard consistency filter
   enforces obligation implies permission, and excludes permission contrary to
   a duty, when both atoms occur in the supplied vocabulary. -/
def deonticallyConsistent {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) : Bool :=
  v.all fun (a, yes) => !yes || a.op != .obligation ||
    (v.holds {a with op := .permission} != some false &&
     v.holds {a with op := .permission, positive := !a.positive} != some true &&
     v.holds {a with positive := !a.positive} != some true)

def Position.describe {P A} (party : P → String) (act : A → String) (v : Position P A) :=
  v.map fun (a, yes) =>
    let verb := match a.op with
      | .agency => "sees to it that" | .obligation => "owes performance of"
      | .permission => "is permitted to perform" | .power => "has power to effect"
    (if yes then "" else "negation of: ") ++ party a.actor ++ " " ++ verb ++ " " ++
      (if a.positive then "" else "omission of ") ++ act a.action ++ " toward " ++ party a.counterparty

/- § 81-405 “owes the AIC”; § 81-702 “Only the member may initiate ... an action”.
   Correlatives read the same relational atom from the other party's perspective. -/
def Position.duty {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (debtor creditor : P) (act : A) :=
  v.holds ⟨.obligation, debtor, creditor, act, true⟩
def Position.claim {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (creditor debtor : P) (act : A) :=
  v.duty debtor creditor act
def Position.liberty {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (p other : P) (a : A) :=
  (v.holds ⟨.obligation, p, other, a, false⟩).map (!·)
abbrev Position.privilege := @Position.liberty
def Position.noClaim {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (other p : P) (a : A) := v.liberty p other a
def Position.power {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (p other : P) (a : A) :=
  v.holds ⟨.power, p, other, a, true⟩
def Position.liability {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (other p : P) (a : A) := v.power p other a
def Position.disability {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (p other : P) (a : A) :=
  (v.power p other a).map (!·)
def Position.immunity {P A} [DecidableEq P] [DecidableEq A] (v : Position P A) (other p : P) (a : A) := v.disability p other a

/- § 81-903 “other provisions or applications ... which can be given effect
   without the invalid provision or application”. Propagate a declared defect
   only along dependencies. Independent provisions remain available. -/
structure Dependency where
  citation : String
  requires_ : List String
  deriving Repr
def sever (draft : List Dependency) (invalid : List String) : List String :=
  let names := draft.map (·.citation)
  let rec close (fuel : Nat) (removed : List String) :=
    match fuel with
    | 0 => removed
    | n+1 =>
      let next := (draft.filter fun row => row.requires_.any (fun dep =>
        removed.contains dep || !names.contains dep)).map (·.citation)
      close n (removed ++ next).eraseDups
  close draft.length invalid

/- § 81-102(1)(d) “total assets exceeding the sum”. Encode ground arithmetic
   and logical conditions for an external SMT solver. Inputs range over complete
   evidence assignments. Each distinct typed question receives a fresh variable.
   The exporter reports unsupported operations and drafting holes explicitly. -/
private abbrev Encoder (Q α : Type) := StateT (List Q) (Except String) α
private def variableName {Q} [DecidableEq Q] (q : Q) : Encoder Q String := do
  let seen ← get
  if !seen.contains q then set (seen ++ [q])
  return "q" ++ toString (seen.idxOf q)

private def sexp (op : String) (args : List String) := "(" ++ String.intercalate " " (op :: args) ++ ")"
private def literalSMT : (t : Ty) → t.Value → String
  | .truth, b => toString b
  | .quantity _, n => toString n
  | .text, str => "\"" ++ str.replace "\"" "\"\"" ++ "\""

private def encode {Q} [s : Signature Q] [DecidableEq Q] : {t : Ty} → Term Q t → Encoder Q String
  | t, .literal x => pure (literalSMT t x)
  | _, .read q => variableName q
  | _, .named _ _ p => encode p
  | _, .gap c why => throw (c ++ " · " ++ why)
  | _, .both a b => return sexp "and" [← encode a, ← encode b]
  | _, .either a b => return sexp "or" [← encode a, ← encode b]
  | _, .neg a => return sexp "not" [← encode a]
  | _, .less a b => return sexp "<" [← encode a, ← encode b]
  | _, .equal a b => return sexp "=" [← encode a, ← encode b]
  | _, .minus a b => do
    let x ← encode a
    let y ← encode b
    return sexp "ite" [sexp "<" [x,y], "0", sexp "-" [x,y]]
  | _, .plus a b => return sexp "+" [← encode a, ← encode b]
  | _, .ifElse c a b => return sexp "ite" [← encode c, ← encode a, ← encode b]
  | _, .threshold n electorate => do
    let votes ← electorate.mapM (fun key => do return sexp "ite" [← variableName key.val, "1", "0"])
    return sexp ">=" [sexp "+" ("0" :: votes), toString n]
  | _, .provided .. => throw "evidence sufficiency requires the three-valued interpreter"
  | _, _ => throw "time-dependent query requires the calendar interpreter"

def smt {Q} [s : Signature Q] [DecidableEq Q] (p : Formula Q) : Except String String := do
  let (assertion, inputs) ← (encode p).run []
  let decls := inputs.zipIdx.flatMap fun (q, i) =>
    let name := "q" ++ toString i
    let sort := match s.sort q with | .truth => "Bool" | .quantity _ => "Int" | .text => "String"
    let decl := "(declare-const " ++ name ++ " " ++ sort ++ ")"
    [decl] ++ (if sort == "Int" then ["(assert (>= " ++ name ++ " 0))"] else [])
  return String.intercalate "\n" (["(set-logic ALL)"] ++ decls ++ ["(assert " ++ assertion ++ ")", "(check-sat)"])
end Legislation
