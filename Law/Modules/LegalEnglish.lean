import Lean
import Law.Modules.LegalEnglish.Condition
import Law.Core.Language

-- [old Proviso] This module is the first Proviso surface. The second is Law.Modules.Proviso.
/-! A small drafting grammar. A rule consists of a subject, a modal, a verb
phrase and an optional condition. The vocabulary supplies typed atomic phrases.
Logical connectives and modals belong to the grammar, never to the vocabulary.
Mixed conjunction and disjunction require a separately defined subcondition. -/
namespace Legislation.LegalEnglish
open Lean

private def raiseDiagnostic {α} (src : Syntax) (d : Conditions.Diagnostic) : MacroM α :=
  Macro.throwErrorAt src s!"{d.code} ({d.disposition}) in {d.rule} [{d.span.start}, {d.span.stop}): {d.message}. {d.suggestion}"

private def preflight (src : StrLit) : MacroM Unit := do
  if let .error d := Conditions.checkedTokens src.getString then raiseDiagnostic src d

private def words (s : String) := s.splitOn " "

private def checkAtom (s : String) : MacroM Unit := do
  unless !s.isEmpty && (words s).all (fun w => !w.isEmpty &&
      w.toList.all (fun c => c.isAlphanum || c == '-' || c == '\'') &&
      !(["and", "or", "not", "if", "when", "unless", "only", "may", "shall", "must",
         "can", "means", "cannot", "plus", "minus", "exceed", "comprise", "includes", "notwithstanding"].contains w.toLower)) do
    Macro.throwError s!"unsupported or compound legal-English phrase: {s}"

declare_syntax_cat legalScope
syntax "using " ident "(" term,* ")" : legalScope

syntax "composing " ident " with " ident "(" term,* ")" : legalScope

private def entry (src : Syntax) (scope : Option (TSyntax `legalScope)) (s : String) : MacroM Lean.Term := do
  let some raw := scope | return mkIdentFrom src (Name.mkSimple s)
  let `(legalScope| using $book:ident ($args,*)) := raw | Macro.throwError "expected a phrasebook"
  let name := mkIdentFrom src (book.getId ++ Name.mkSimple s)
  if args.getElems.isEmpty then return name
  `($name $args*)

declare_syntax_cat reading
syntax "|" str " => " term : reading
/-- Each reading is a typed declaration with a name in the book's namespace.
The parameters bind the company, motion, time or other subject of the clause. -/
syntax "phrasebook " ident bracketedBinder* " where " reading+ : command
macro_rules
  | `(phrasebook $book:ident $params:bracketedBinder* where $rows:reading*) => do
    let mut decls := #[]
    for row in rows do
      let `(reading| | $phrase:str => $body:term) := row | Macro.throwError "expected a reading"
      preflight phrase
      checkAtom phrase.getString
      let name := mkIdentFrom phrase (book.getId ++ Name.mkSimple phrase.getString)
      decls := decls.push (← `(set_option linter.unusedVariables false in def $name $params* := $body))
    return Lean.mkNullNode decls

private def applyContext (t : Lean.Term) (ctx : Option Lean.Term) : MacroM Lean.Term :=
  match ctx with
  | some x => `($t $x)
  | none => pure t

private def quantity (src : Syntax) (scope : Option (TSyntax `legalScope)) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  for (word, op) in [(" plus ", ``Term.plus), (" minus ", ``Term.minus)] do
    if let [lhs, rhs] := s.splitOn word then
      checkAtom lhs
      checkAtom rhs
      let a ← applyContext (← entry src scope lhs) ctx
      let b ← applyContext (← entry src scope rhs) ctx
      return ← `($(mkIdent op) $a $b)
  checkAtom s
  applyContext (← entry src scope s) ctx

private def test (src : Syntax) (scope : Option (TSyntax `legalScope)) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  if let [lhs, rhs] := s.splitOn " exceed " then
    let a ← quantity src scope lhs ctx
    let b ← quantity src scope rhs ctx
    return ← `(Legislation.Term.less $b $a)
  checkAtom s
  applyContext (← entry src scope s) ctx

private def nounSpelling (s : String) :=
  if s.startsWith "The " then "the " ++ (s.drop 4).toString else s

private def namedReading (src : Syntax) (book : Ident) (args : Array Lean.Term) (key : String) :
    MacroM Lean.Term := do
  checkAtom key
  let name := mkIdentFrom src (book.getId ++ Name.mkSimple key)
  if args.isEmpty then return name
  `($name $args*)

/-- In a composed vocabulary, definite noun phrases are resolved independently.
Direct objects start with “the”. A predicate without an object takes its subject alone. -/
private def application (src : Syntax) (scope : TSyntax `legalScope)
    (subject predicate : String) : MacroM Lean.Term := do
  let `(legalScope| composing $n:ident with $v:ident ($args,*)) := scope | Macro.throwError "expected a composed vocabulary"
  let who ← namedReading src n args.getElems (nounSpelling subject)
  match predicate.splitOn " the " with
  | [verb] => `($(← namedReading src v args.getElems verb) $who)
  | [verb, object] =>
    let whom ← namedReading src n args.getElems ("the " ++ object)
    `($(← namedReading src v args.getElems verb) $who $whom)
  | _ => Macro.throwError "expected one direct object"

private def isComposed (scope : TSyntax `legalScope) : Bool :=
  match scope with
  | `(legalScope| composing $_:ident with $_:ident ($_:term,*)) => true
  | _ => false

private def predication (src : Syntax) (scope : TSyntax `legalScope) (s : String) : MacroM Lean.Term := do
  let `(legalScope| composing $book:ident with $_:ident ($_,*)) := scope | Macro.throwError "expected a noun vocabulary"
  let ws := words s
  let mut subjects := #[]
  for i in [1:ws.length] do
    let phrase := nounSpelling (String.intercalate " " (ws.take i))
    let names ← Macro.resolveGlobalName (book.getId ++ Name.mkSimple phrase)
    if names.any (fun (_, fields) => fields.isEmpty) then subjects := subjects.push (phrase, i)
  let #[(subject, size)] := subjects | Macro.throwError s!"expected one declared subject in: {s}"
  application src scope subject (String.intercalate " " (ws.drop size))

syntax "legal_quantity " str (legalScope)? : term
macro_rules
  | `(legal_quantity $s:str $[$scope:legalScope]?) => do
    preflight s
    quantity s scope s.getString none

/-- A free relative supplies an object description to its governing predicate.
The verb's typed reading determines how that description is used. -/
structure Relative (Q α : Type) [Signature Q] where
  describes : α → Formula Q

private def wrapNegations (frame : Conditions.Frame) (body : Lean.Term) : MacroM Lean.Term := do
  let mut result := body
  for _ in frame.negations do result ← `(Legislation.Term.neg $result)
  return result

private def condition (src : Syntax) (scope : Option (TSyntax `legalScope)) (s : String) (ctx : Option Lean.Term) : MacroM Lean.Term := do
  let parsed ← match Conditions.parse s with
    | .ok ast => pure ast
    | .error d => raiseDiagnostic src d
  let mut terms := #[]
  for leaf in parsed.literals do
    let resolve := fun atom => match scope with
      | some book => if isComposed book then predication src book atom else test src scope atom ctx
      | none => test src none atom ctx
    let verb ← resolve leaf.matrix.phrase
    let body ← match leaf.object with
      | none => pure verb
      | some obj => do
        let predicate ← resolve obj.predicate.phrase
        let arg := mkIdent (← Macro.addMacroScope `candidate)
        let matchesBody ← wrapNegations obj.predicate (← `($predicate $arg))
        `($verb (Relative.mk (fun $arg => $matchesBody)))
    terms := terms.push (← wrapNegations leaf.matrix body)
  let mut result := terms[0]!
  for t in terms.extract 1 terms.size do
    result ← if parsed.joiner == some .all then `(Legislation.Term.both $result $t)
      else `(Legislation.Term.either $result $t)
  return result

syntax "legal_condition " str (legalScope)? (" at " term)? : term
macro_rules
  | `(legal_condition $s:str $[$scope:legalScope]? $[at $ctx]?) => condition s scope s.getString ctx

/-- A necessary condition restricts an existing grant for this precise force and act. -/
structure Limit (Q Act : Type) [Signature Q] where
  citation : String
  required : Formula Q
  force : Force
  act : Act

def Limit.restrict {Q Act} [Signature Q] (limit : Limit Q Act) (grant : Rule Q Act)
    (_ : grant.force = limit.force) (_ : grant.consequence = limit.act) : Rule Q Act :=
  { grant with condition := .both limit.required grant.condition }

private def onceParts (body : String) : MacroM (String × String) := do
  let some rest := body.dropPrefix? "Once " | Macro.throwError "expected an initial Once condition"
  let [guard, main] := rest.toString.splitOn ", " | Macro.throwError "expected one comma after the Once condition"
  return (guard, main)

/-- A description can identify a particular record and the evidence that
makes the description true. Recognition requires both that evidence and the
condition stated in the sentence. -/
structure Evidenced (Q α : Type) [Signature Q] where
  referent : α
  evidence : Formula Q

private def parseProvision (cite s : StrLit) (scope : Option (TSyntax `legalScope))
    (ctx : Option Lean.Term) (limit : Bool) (record : Bool := false) (status : Bool := false) : MacroM Lean.Term := do
    if let some book := scope then
      if isComposed book && ctx.isSome then Macro.throwError "pass context through the noun and verb books"
    preflight s
    let raw := s.getString
    unless raw.endsWith "." do Macro.throwError "expected a final period"
    let body := (raw.dropEnd 1).toString.replace " while " " when "
    unless (body.contains " only when ") == limit do
      Macro.throwError "only when expresses a limit on a grant; use legal_limit for that construction"
    let front := if body.startsWith "If " then some "If " else if body.startsWith "Once " then some "Once " else none
    let pieces ← if let some lead := front then do
      if limit || body.contains " when " then Macro.throwError "expected one shared execution condition"
      let [guard, main] := ((body.drop lead.length).toString).splitOn ", " | Macro.throwError "expected a fronted condition followed by one comma"
      pure [main, guard]
    else if body.contains " unless " then do
      unless body.contains " must not " || body.contains " shall not " do
        Macro.throwError "unless is supported on prohibitions"
      let [main, exception] := body.splitOn " unless " | Macro.throwError "expected a single exception"
      if exception.contains " and " || exception.contains " or " then Macro.throwError "name the compound exception"
      pure [main, "it is false that " ++ exception]
    else pure (body.splitOn (if limit then " only when " else if body.contains " if " then " if " else " when "))
    let guard ← match pieces with
      | [_] => `(Legislation.Term.literal true)
      | [_, g] => condition s scope g ctx
      | _ => Macro.throwError "expected at most one when-clause"
    let mut main := pieces.head!
    -- An evidenced record may carry a further qualification inside a
    -- fronted condition: Once G, the decision counts as X if it is signed.
    let mut qualification : Option Lean.Term := none
    if record && front.isSome then
      if let [head, test] := main.splitOn " if " then
        main := head
        qualification := some (← condition s scope test ctx)
    if status then
      if let some subject := main.dropSuffix? " takes effect" then
        main := subject.toString ++ " is recognized as effective"
      else if let [subject, complement] := main.splitOn " is " then
        main := subject ++ " is recognized as " ++ complement
      else if let [subject, object] := main.splitOn " requires " then
        main := subject ++ " is recognized as requiring " ++ object
      else Macro.throwError "expected a statement of status"

    for (modal, force) in [(" must not ", ``Force.mustNot), (" must ", ``Force.must), (" shall not ", ``Force.mustNot), (" shall ", ``Force.must),
        (" may ", ``Force.may), (" has power to ", ``Force.empowered), (" has the power to ", ``Force.empowered),
        (" counts as ", ``Force.countsAs), (" is recognized as ", ``Force.countsAs)] do
      if let [subject, verb] := main.splitOn modal then
        checkAtom subject
        checkAtom verb
        -- A verb takes a typed subject. Vocabulary entries can restrict its
        -- domain, e.g. to the trustee or key holders alone.
        if record then
          unless force == ``Force.countsAs do Macro.throwError "expected a recognition of an evidenced subject"
          let who ← applyContext (← entry s scope subject) ctx
          let action ← applyContext (← `($(← entry s scope verb) (Evidenced.referent $who))) ctx
          let evidence ← match qualification with
            | none => `(Evidenced.evidence $who)
            | some q => `(Legislation.Term.both (Evidenced.evidence $who) $q)
          return ← `(Legislation.Rule.mk $cite (.both $evidence $guard) .countsAs $action .unspecified none)
        let unary := do
          let who ← applyContext (← entry s scope subject) ctx
          applyContext (← `($(← entry s scope verb) $who)) ctx
        let action ← match scope with
          | some book => if isComposed book then application s book subject verb else unary
          | none => unary
        if limit then return ← `(Limit.mk $cite $guard $(mkIdent force) $action)
        return ← `(Legislation.Rule.mk $cite $guard $(mkIdent force) $action .unspecified none)
    Macro.throwError "expected a single legal-English modal"
syntax "legal_rule " str str (legalScope)? (" at " term)? : term
macro_rules
  | `(legal_rule $cite:str $s:str $[$scope:legalScope]? $[at $ctx]?) => parseProvision cite s scope ctx false

syntax "legal_status " str str legalScope : term
macro_rules
  | `(legal_status $cite:str $s:str $scope:legalScope) => parseProvision cite s scope none false false true

syntax "legal_recognition " str str legalScope : term
macro_rules
  | `(legal_recognition $cite:str $s:str $scope:legalScope) => parseProvision cite s scope none false true

syntax "legal_limit " str str (legalScope)? (" at " term)? : term
macro_rules
  | `(legal_limit $cite:str $s:str $[$scope:legalScope]? $[at $ctx]?) => parseProvision cite s scope ctx true

declare_syntax_cat powerItem
syntax "|" ident " => " str : powerItem
/-- A shared lead-in scopes each separately named power. Numbering is presentational. -/
syntax "legal_powers " str str bracketedBinder* " : " term legalScope " where " powerItem+ : command
macro_rules
  | `(legal_powers $cite:str $head:str $params:bracketedBinder* : $ty:term $scope:legalScope where $items:powerItem*) => do
    preflight head
    if items.size > Conditions.maxOperands then raiseDiagnostic head (Conditions.overBudget ⟨0, 0⟩ "too many powers")
    let (guard, main) ← onceParts head.getString
    let some who := main.dropSuffix? " has the following powers." | Macro.throwError "expected a list of powers"
    let mut decls := #[]
    for item in items do
      let `(powerItem| | $name:ident => $text:str) := item | Macro.throwError "expected a named power"
      preflight text
      let some act := text.getString.dropPrefix? "To " | Macro.throwError "expected an infinitive beginning with To"
      let sentence := Syntax.mkStrLit ("Once " ++ guard ++ ", " ++ who.toString ++ " has the power to " ++ act.toString)
      let rule ← parseProvision cite sentence scope none false
      decls := decls.push (← `(def $name $params* : $ty := $rule))
    return Lean.mkNullNode decls

/-- Coordinated duties and powers share their subjects and conditions.
Each verb phrase produces a distinct rule with the force of the lead-in. -/
syntax "legal_pair " str str "(" ident "," ident ")" bracketedBinder* " : " term legalScope : command
macro_rules
  | `(legal_pair $cite:str $text:str ($first:ident, $second:ident) $params:bracketedBinder* : $ty:term $scope:legalScope) => do
    preflight text
    let raw := text.getString
    let some body := raw.dropSuffix? "." | Macro.throwError "expected a period"
    let [guard, main] := body.toString.splitOn ", " | Macro.throwError "expected a fronted condition"
    for (modal, joiner) in [(" must ", " and "), (" has power to ", " and to ")] do
      if let [subject, actions] := main.splitOn modal then
        let [a, b] := actions.splitOn joiner | Macro.throwError "expected two coordinated acts"
        let build := fun (name : Ident) (action : String) => do
          let sentence := Syntax.mkStrLit (guard ++ ", " ++ subject ++ modal ++ action ++ ".")
          let rule ← parseProvision cite sentence scope none false
          `(def $name $params* : $ty := $rule)
        return Lean.mkNullNode #[← build first a, ← build second b]
    Macro.throwError "expected coordinated duties or powers"

/-- A definition gives a term the meaning of a declared reading or of a
condition over declared readings. The meaning keeps its reading's type, so a
connective is allowed only where the readings are formulas. The term may sit
in quotation marks; it must be a phrase in its own right. -/
structure Definition (α : Type) where
  citation : String
  term : String
  meaning : α

private def unquote (s : String) : String :=
  match s.dropPrefix? "“" with
  | some rest => match rest.toString.dropSuffix? "”" with
    | some core => core.toString
    | none => s
  | none => match s.dropPrefix? "\"" with
    | some rest => match rest.toString.dropSuffix? "\"" with
      | some core => core.toString
      | none => s
    | none => s

syntax "legal_definition " str str (legalScope)? (" at " term)? : term
macro_rules
  | `(legal_definition $cite:str $s:str $[$scope:legalScope]? $[at $ctx]?) => do
    preflight s
    let raw := s.getString
    unless raw.endsWith "." do Macro.throwError "expected a final period"
    let body := (raw.dropEnd 1).toString
    let [lhs, rhs] := body.splitOn " means " | Macro.throwError "expected one term, means, and its meaning"
    let term := unquote lhs
    checkAtom term
    let meaning ← condition s scope rhs ctx
    `(Definition.mk $cite $(Syntax.mkStrLit term) $meaning)

/-- A declarative clause defines a typed relationship. Both noun phrases
must denote values of the same type; membership requires a matching list. -/
syntax "legal_fact " str (legalScope)? (" at " term)? : term
macro_rules
  | `(legal_fact $s:str $[$scope:legalScope]? $[at $ctx]?) => do
    preflight s
    let raw := s.getString
    unless raw.endsWith "." do Macro.throwError "expected a final period"
    let body := (raw.dropEnd 1).toString
    -- A single recorded value may apply to several distinct items. Each
    -- lookup is checked separately, including an undetermined value.
    for (link, field) in [(" is the recorded owner of ", "recorded owner"),
                          (" is the designated approver for ", "designated approver"),
                          (" is recorded for ", "recorded owner")] do
      if let [value, objects] := body.splitOn link then
        if link == " is recorded for " && value != "No owner" then Macro.throwError "expected an ownership statement"
        checkAtom value
        let target ← applyContext (← entry s scope value) ctx
        let projection ← applyContext (← entry s scope field) ctx
        let mut facts := #[]
        for part in objects.splitOn " and " do
          for obj in part.splitOn ", " do
            checkAtom obj
            let arg ← applyContext (← entry s scope obj) ctx
            facts := facts.push (← `($projection $arg = $target))
        let mut result := facts.back!
        for f in facts.pop.reverse do result ← `($f ∧ $result)
        return result
    if let some membership := body.dropPrefix? "The sole member of " then
      let [company, member] := membership.toString.splitOn " is " | Macro.throwError "expected a company and its sole member"
      checkAtom company
      checkAtom member
      let relation ← applyContext (← entry s scope "member of") ctx
      let c ← applyContext (← entry s scope company) ctx
      let m ← applyContext (← entry s scope member) ctx
      return ← `(∀ candidate, $relation $c candidate ↔ candidate = $m)
    if let [subject, items] := body.splitOn " comprise " then
      checkAtom subject
      let [initial, last] := items.splitOn " and " | Macro.throwError "expected a final and in the list"
      let mut values := #[]
      for item in initial.splitOn ", " ++ [last] do
        checkAtom item
        values := values.push (← applyContext (← entry s scope item) ctx)
      let predicate ← applyContext (← entry s scope subject) ctx
      return ← `(∀ x, $predicate x ↔ x ∈ [$[$values],*])
    for relation in [" is included in ", " is ", " are "] do
      if let [lhs, rhs] := body.splitOn relation then
        checkAtom lhs
        let a ← applyContext (← entry s scope lhs) ctx
        let b ← quantity s scope rhs ctx
        if relation == " is included in " then return ← `($a ∈ $b)
        return ← `($a = $b)
    Macro.throwError "expected a defined relation between noun phrases"
end Legislation.LegalEnglish
