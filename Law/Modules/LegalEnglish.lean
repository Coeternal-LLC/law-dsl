import Lean
import Law.Core.Language

/-! A small drafting grammar. A rule consists of a subject, a modal, a verb
phrase and an optional condition. The vocabulary supplies typed atomic phrases.
Logical connectives and modals belong to the grammar, never to the vocabulary.
Mixed conjunction and disjunction require a separately defined subcondition. -/
namespace Legislation.LegalEnglish
open Lean

private def words (s : String) := s.splitOn " "

private def checkAtom (s : String) : MacroM Unit := do
  unless !s.isEmpty && (words s).all (fun w => !w.isEmpty &&
      w.toList.all (fun c => c.isAlphanum || c == '-' || c == '\'') &&
      !(["and", "or", "not", "if", "when", "unless", "only", "may", "shall", "must",
         "can", "means", "cannot", "plus", "minus", "exceed", "comprise"].contains w.toLower)) do
    Macro.throwError s!"unsupported or compound legal-English phrase: {s}"

private def entry (src : Syntax) (s : String) := mkIdentFrom src (Name.mkSimple s)

private def applyContext (t : Lean.Term) (ctx : Option Lean.Term) : MacroM Lean.Term :=
  match ctx with
  | some x => `($t $x)
  | none => pure t

private def quantity (src : Syntax) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  for (word, op) in [(" plus ", ``Term.plus), (" minus ", ``Term.minus)] do
    if let [lhs, rhs] := s.splitOn word then
      checkAtom lhs
      checkAtom rhs
      let a ← applyContext (entry src lhs) ctx
      let b ← applyContext (entry src rhs) ctx
      return ← `($(mkIdent op) $a $b)
  checkAtom s
  applyContext (entry src s) ctx

private def test (src : Syntax) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  if let [lhs, rhs] := s.splitOn " exceed " then
    let a ← quantity src lhs ctx
    let b ← quantity src rhs ctx
    return ← `(Legislation.Term.less $b $a)
  checkAtom s
  applyContext (entry src s) ctx

syntax "legal_quantity " str : term
macro_rules
  | `(legal_quantity $s:str) => quantity s s.getString none

private def condition (src : Syntax) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  let conjunction := (s.splitOn " and ").length > 1
  let disjunction := (s.splitOn " or ").length > 1
  if conjunction && disjunction then Macro.throwError "name the grouped subcondition first"
  let parts := s.splitOn (if conjunction then " and " else " or ")
  let mut terms := #[]
  for part in parts do
    let negated := part.startsWith "it is false that "
    let atom := if negated then (part.drop "it is false that ".length).toString else part
    let t ← test src atom ctx
    terms := terms.push (← if negated then `(Legislation.Term.neg $t) else pure t)
  let mut result := terms[0]!
  for t in terms.extract 1 terms.size do
    result ← if conjunction then `(Legislation.Term.both $result $t)
      else `(Legislation.Term.either $result $t)
  return result

syntax "legal_condition " str (" at " term)? : term
macro_rules
  | `(legal_condition $s:str $[at $ctx]?) => condition s s.getString ctx

syntax "legal_rule " str str (" at " term)? : term
macro_rules
  | `(legal_rule $cite:str $s:str $[at $ctx]?) => do
    let raw := s.getString
    unless raw.endsWith "." do Macro.throwError "expected a final period"
    let body := (raw.dropEnd 1).toString
    let pieces := body.splitOn (if body.contains " only when " then " only when " else " when ")
    let guard ← match pieces with
      | [_] => `(Legislation.Term.literal true)
      | [_, g] => condition s g ctx
      | _ => Macro.throwError "expected at most one when-clause"
    let main := pieces.head!
    for (modal, force) in [(" shall not ", ``Force.mustNot), (" shall ", ``Force.must),
        (" may ", ``Force.may), (" has power to ", ``Force.empowered),
        (" is recognized as ", ``Force.countsAs)] do
      if let [subject, verb] := main.splitOn modal then
        checkAtom subject
        checkAtom verb
        -- A verb takes a typed subject. Vocabulary entries can restrict its
        -- domain, e.g. to the trustee or key holders alone.
        let who ← applyContext (entry s subject) ctx
        let action ← applyContext (← `($(entry s verb) $who)) ctx
        return ← `(Legislation.Rule.mk $cite $guard $(mkIdent force) $action .unspecified none)
    Macro.throwError "expected a single legal-English modal"
/-- A declarative clause defines a typed relationship. Both noun phrases
must denote values of the same type; membership requires a matching list. -/
syntax "legal_fact " str (" at " term)? : term
macro_rules
  | `(legal_fact $s:str $[at $ctx]?) => do
    let raw := s.getString
    unless raw.endsWith "." do Macro.throwError "expected a final period"
    let body := (raw.dropEnd 1).toString
    if let [subject, items] := body.splitOn " comprise " then
      checkAtom subject
      let [initial, last] := items.splitOn " and " | Macro.throwError "expected a final and in the list"
      let mut values := #[]
      for item in initial.splitOn ", " ++ [last] do
        checkAtom item
        values := values.push (← applyContext (entry s item) ctx)
      let predicate ← applyContext (entry s subject) ctx
      return ← `(∀ x, $predicate x ↔ x ∈ [$[$values],*])
    for relation in [" is included in ", " is ", " are "] do
      if let [lhs, rhs] := body.splitOn relation then
        checkAtom lhs
        let a ← applyContext (entry s lhs) ctx
        let b ← quantity s rhs ctx
        if relation == " is included in " then return ← `($a ∈ $b)
        return ← `($a = $b)
    Macro.throwError "expected a defined relation between noun phrases"
end Legislation.LegalEnglish
