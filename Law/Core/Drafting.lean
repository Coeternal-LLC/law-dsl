import Lean
import Law.Core.Language

/-! § 81-102(19) “Minimum capital amount” means an amount equal to the amount
determined by the Secretary of State. A drafter declares a question's arguments,
answer sort, citation and issuer together. The command generates a closed Lean
datatype, typed question constructors and a Signature. Derived concepts cannot
appear as evidence unless the legislature explicitly changes its vocabulary. -/
namespace Legislation
/- § 81-103(b) “from all the facts known to the person at the time in question”.
   Give each subject a readable identity in the trace. New subject types can
   supply a label without changing their equality or their evidence keys. -/
class SubjectLabel (α : Type) where
  display : α → String
export SubjectLabel (display)
instance (priority := low) [Repr α] : SubjectLabel α := ⟨reprStr⟩
instance [SubjectLabel α] : SubjectLabel (List α) :=
  ⟨fun values => "[" ++ String.intercalate ", " (values.map display) ++ "]"⟩

def readableName (raw : String) : String := Id.run do
  let mut out := ""
  let mut lastLower := false
  for ch in raw.toList do
    if lastLower && ch.isUpper then out := out.push ' '
    out := out.push ch.toLower
    lastLower := ch.isLower
  return out

def evidenceLabel (group memberName : String) (subjects : List String) : String :=
  readableName group ++ " · " ++ readableName ((memberName.splitOn ".").getLastD memberName) ++
    (if subjects.isEmpty then "" else " (" ++ String.intercalate ", " subjects ++ ")")
end Legislation

namespace Legislation.Drafting
open Lean Elab Command

declare_syntax_cat evidenceParam
syntax "(" ident+ " : " term ")" : evidenceParam
declare_syntax_cat evidenceRow
syntax "|" ident evidenceParam* " fields " "[" ident,+ "]" " returns " term
       " issuedBy " term " citing " str : evidenceRow
syntax (name := vocabulary) "evidence_vocabulary " ident " withIssuer " term " where " evidenceRow+ : command

/- § 8005(b) “meets all of the following”. Each input has a distinct constructor
and argument telescope. Lean elaborates the generated code and checks scope,
dependencies, result units, and the identity of each authorized issuer. -/
private structure InputRow where
  name : String
  params : String
  args : List String
  labels : List String
  result : String
  issuer : String
  citation : String
  deriving Inhabited

private def spelling (x : Syntax) : String := (x.reprint.getD (toString x)).trimAscii.copy
private def readInput (raw : TSyntax `evidenceRow) : CommandElabM InputRow := do
  let `(evidenceRow| | $n:ident $ps:evidenceParam* fields [$fs:ident,*] returns $r:term
      issuedBy $who:term citing $cite:str) := raw | throwErrorAt raw "expected an evidence declaration"
  let mut names := #[]
  let mut binders := #[]
  for param in ps do
    let `(evidenceParam| ($ids:ident* : $ty:term)) := param | throwErrorAt param "expected typed subjects"
    let words := ids.map (fun id => id.getId.toString)
    names := names ++ words
    binders := binders.push ("(" ++ String.intercalate " " words.toList ++ " : " ++ spelling ty ++ ")")
  return ⟨n.getId.toString, String.intercalate " " binders.toList, names.toList,
    fs.getElems.toList.map (fun f => f.getId.toString), spelling r, spelling who, spelling cite⟩

private def emitCommand (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok cmd => elabCommand cmd
  | .error msg => throwError "generated declaration failed to parse\n{source}\n{msg}"

/- § 8001(1) “means as defined under § 81-102”. A question's constructor is
available by name to every later provision. Internal constructor groups keep the
generated equality decision linear in the number of small dispatch tables. -/
private def rowType (r : InputRow) := r.name.capitalize ++ "Field"
private def telescope (r : InputRow) := r.params ++ " (field : " ++ rowType r ++ ")"
private def arguments (r : InputRow) := String.intercalate " " (r.args ++ ["field"])

@[command_elab vocabulary] def elaborateVocabulary : CommandElab := fun stx => do
  let `(evidence_vocabulary $q:ident withIssuer $auth:term where $rs:evidenceRow*) := stx
    | throwUnsupportedSyntax
  let rows ← rs.mapM readInput
  let name := q.getId.toString
  let mut variants := #[]
  let mut aliases := #[]
  for r in rows do
    emitCommand ("inductive " ++ rowType r ++ " where\n  | " ++ String.intercalate " | " r.labels ++
      "\n  deriving Repr, DecidableEq")
  for start in [:rows.size:12] do
    let batch := rows.extract start (start + 12)
    let key := batch[0]!.name ++ "Inputs"
    let group := key.capitalize
    let cs := batch.map (fun r => "  | " ++ r.name ++ " " ++ telescope r)
    emitCommand ("inductive " ++ group ++ " where\n" ++ String.intercalate "\n" cs.toList ++
      "\n  deriving Repr, DecidableEq")
    variants := variants.push ("  | " ++ key ++ " (input : " ++ group ++ ")")
    for r in batch do
      aliases := aliases.push ("@[match_pattern] abbrev " ++ name ++ "." ++ r.name ++ " " ++ telescope r ++
        " : " ++ name ++ " := ." ++ key ++ " (." ++ r.name ++ " " ++ arguments r ++ ")")
  emitCommand ("inductive " ++ name ++ " where\n" ++ String.intercalate "\n" variants.toList ++
    "\n  deriving Repr, DecidableEq")
  for a in aliases do emitCommand a
  let dispatch := fun (header : String) (value : InputRow → String) => do
    let branches := rows.map (fun r =>
      let expression := value r
      let names := ((expression.splitOn "\"").headD "").split (fun ch => !(ch.isAlphanum || ch == '_'))
      let patterns := r.args.map (fun a => if names.any (fun word => word.copy == a) then a else "_")
      "  | ." ++ r.name ++ " " ++ String.intercalate " " patterns ++ " _ => " ++ expression)
    emitCommand ("set_option linter.unusedVariables false in\n" ++ header ++ "\n" ++ String.intercalate "\n" branches.toList)
  dispatch ("abbrev " ++ name ++ ".ty : " ++ name ++ " → Legislation.Ty") (·.result)
  dispatch ("def " ++ name ++ ".issuer : " ++ name ++ " → " ++ spelling auth) (·.issuer)
  dispatch ("def " ++ name ++ ".source : " ++ name ++ " → String") (·.citation)
  let descriptions := rows.map fun r =>
    let items := r.args.map (fun arg => "Legislation.display " ++ arg)
    "  | ." ++ r.name ++ " " ++ arguments r ++ " => Legislation.evidenceLabel " ++ reprStr r.name ++
    " (reprStr field) [" ++ String.intercalate ", " items ++ "]"
  emitCommand ("def " ++ name ++ ".describe : " ++ name ++ " → String\n" ++ String.intercalate "\n" descriptions.toList)
  emitCommand ("instance : Legislation.Signature " ++ name ++ " where\n  Authority := " ++ spelling auth ++
    "\n  sort := " ++ name ++ ".ty\n  authority := " ++ name ++ ".issuer\n  citation := " ++ name ++
    ".source\n  describe := " ++ name ++ ".describe\n  attribution := Legislation.display\n  requiresCitation := Legislation.CitationPolicy.requiresCitation")
end Legislation.Drafting
