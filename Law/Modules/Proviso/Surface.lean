import Lean
import Law.Core.Language

/-! # Proviso, second surface

A document is written as sentences, each written once. The Lean lines beside
the text tie phrases to parties, assets, acts and evidence questions.

* A defining sentence, “X” means …, adds a term for the whole document. It is
  narrower only where it begins “For purposes of this article” or “this clause”.
* A term may be used before the sentence that defines it if the text says where
  the definition is: “held funds (defined in Article XI)”.
* `sorry "sentence"` keeps a sentence that is not compiled yet.
* A sentence that does not parse may stay, with the text that is compiled in
  its place: `"original" read as "substitute", …`, or `read as nothing`.
  `added "sentence"` supplies text that the original lacks. An article in
  `mode strict` allows none of these.

* A sentence that ends in a colon introduces a list: numbered powers, lettered items that each
  take the place of “each of the following”, or lettered conditions after “if:”, “when:”,
  “while:” or “unless:”.
* “X may … only when C” limits a permission that another sentence grants, and is compiled into
  that permission. A limit stated for a narrower kind of thing (`category … kind of …`) applies
  to the things of that kind.
* “Only X may …” and “X alone has power to …” also put the act beyond everyone else.
* “X has power to …” and “X may …” can be used as conditions: they hold when the sentences
  that grant them say so.
* “‘The Trustee’ means the person who …” defines a role. A later sentence that names the
  Trustee speaks of each person who holds it.

Nothing is compiled until the file ends. Every sentence is then read, and
definitions are compiled definitions in the order they depend on each other, and then reports
what is unused, unassigned or undecided.

The first surface is `Law.Modules.LegalEnglish` (phrasebooks). -/
namespace Legislation.Proviso

register_option proviso.strict : Bool := {
  defValue := false
  descr := "every sentence of the article must itself compile; no `read as` or `added`" }
register_option proviso.trace : Bool := {
  defValue := false
  descr := "report what each sentence parses to" }

/-! ## Support for the generated terms -/
section support
variable {Q : Type} [s : Signature Q]

/-- The issuer of every evidence question that a term reads. -/
def issuers : {t : Ty} → Term Q t → List s.Authority
  | _, .threshold _ electorate => electorate.map (fun k => s.authority k.val)
  | _, .shiftMonths d _ => issuers d
  | _, .nthScheduledDay d scheduled _ _ => issuers d ++ issuers scheduled
  | _, .civilYear d => issuers d
  | _, .dayStart d => issuers d
  | _, .provided premise body => issuers premise ++ issuers body
  | _, .clock => []
  | _, .literal _ => []
  | _, .read q => [s.authority q]
  | _, .gap .. => []
  | _, .named _ _ body => issuers body
  | _, .both a b => issuers a ++ issuers b
  | _, .either a b => issuers a ++ issuers b
  | _, .neg p => issuers p
  | _, .minus a b => issuers a ++ issuers b
  | _, .plus a b => issuers a ++ issuers b
  | _, .less a b => issuers a ++ issuers b
  | _, .equal a b => issuers a ++ issuers b
  | _, .ifElse c a b => issuers c ++ issuers a ++ issuers b
  | _, .atRecordTime p => issuers p
  | _, .asOf instant p => issuers instant ++ issuers p
  | _, .atTime _ p => issuers p
  | _, .readAt index _ issuer _ _ => issuers index ++ [issuer]

/-- A quantity that belongs to a dated statement. It becomes a term once the
text says which statement: “at the most recent valuation, …”. -/
abbrev Figure (Q : Type) [Signature Q] (t : Ty) := Term Q (.quantity .minutes) → Term Q t

/-- “Q reported by X”. The sentence compiles only if Q reads some evidence and
X is the declared issuer of every evidence question that Q reads. -/
def attributedAt {t} (f : Figure Q t) (who : s.Authority)
    (_ : issuers (f .clock) = List.replicate (issuers (f .clock)).length who)
    (_ : (issuers (f .clock)).isEmpty = false) : Figure Q t := f

/-- “Q reported by X”, for a quantity that belongs to no dated statement. -/
def attributed {t} (body : Term Q t) (who : s.Authority)
    (_ : issuers body = List.replicate (issuers body).length who)
    (_ : (issuers body).isEmpty = false) : Term Q t := body

/-- A dated statement, such as a valuation. `time` reads the time of the latest
one on record. `states` holds the amounts that the text says it covers. -/
structure Occasion (Q : Type) [Signature Q] where
  name : String
  time : Term Q (.quantity .minutes)
  states : List (Figure Q (.quantity .cents))

/-- “at the most recent valuation, …”. The body reads the figures recorded for
that statement. A statement dated after the time in question settles nothing. -/
def Occasion.atLatest {t} (o : Occasion Q) (body : Term Q t) : Term Q t :=
  .named o.name ("at the most recent " ++ o.name) (.provided (.neg (.less .clock o.time)) body)

/-- A whole-dollar amount. Money is stored in cents. -/
def dollars (n : Nat) : Term Q (.quantity .cents) := .literal (n * 100)
end support

/-- “The R of X is Y.” The text asserts it, and the declaration beside the text must agree. -/
abbrev SameAs {α : Type} (a b : α) : Prop := a = b

/-- A value that the document either states or leaves undecided. -/
inductive Decided (α : Type) where
  | known (value : α)
  | undecided
  deriving Repr, DecidableEq

/-- An ownership declaration. -/
structure Owned (α β : Type) where
  thing : α
  owner : Decided β
  deriving Repr

/-- “X owns A” as a condition. It is unknown while the owner is undecided. -/
def ownedBy {Q : Type} [Signature Q] {α β : Type} [DecidableEq β] (o : Owned α β) (x : β) : Term Q .truth :=
  match o.owner with
  | .known y => .literal (decide (y = x))
  | .undecided => .gap "sorry" "the owner is undecided"

/-- “X may … only when C”: a necessary condition on a permission that another sentence grants. -/
structure Limit (Q Act : Type) [Signature Q] where
  citation : String
  required : Formula Q
  force : Force
  act : Act

/-- “A migration is a kind of change.” A limit stated for the narrower kind applies to a
permission granted for the wider one, wherever the thing is of the narrower kind. -/
class KindOf (α β : Type) where
  narrow : β → Option α

def narrowed {Q : Type} [Signature Q] {α : Type} (thing : Option α) (required : α → Formula Q) : Formula Q :=
  match thing with
  | some x => required x
  | none => .literal true

class HasUndecided (α : Type) where
  undecided : String → α
instance {Q : Type} [Signature Q] {t : Ty} : HasUndecided (Term Q t) := ⟨fun name => .gap "sorry" name⟩
instance {α : Type} : HasUndecided (Decided α) := ⟨fun _ => .undecided⟩

open Lean Elab Term in
/-- One noun can name a party in several roles. The sentence decides which. -/
elab "proviso_pick% " phrase:str " [" options:term,* "]" : term <= expected => do
  tryPostponeIfMVar expected
  for option in options.getElems do
    let saved ← saveState
    try
      let e ← withoutErrToSorry (elabTerm option none)
      synthesizeSyntheticMVarsNoPostponing
      if ← Meta.isDefEq (← Meta.inferType e) expected then return e
      saved.restore
    catch _ => saved.restore
  throwError "“{phrase.getString}” is not declared in the role this sentence needs ({expected})"

/-! ## What the reader keeps while a file is read -/
open Lean Elab Command

inductive Origin where
  | written
  | substitute (original : String)
  | added
  deriving Inhabited

structure Recorded where
  src : Syntax
  text : String
  inArticle : Option String
  number : Option String
  title : Option String
  index : Nat
  origin : Origin
  trace : Bool
  skip : Bool := false
  deriving Inhabited

structure Cursor where
  opened : List String := []
  within : Option (String × String × String) := none
  counts : List (String × Nat) := []
  sentences : Array Recorded := #[]
  unread : Array String := #[]
  pending : Array String := #[]
  home : Name := .anonymous
  deriving Inhabited

initialize cursor : IO.Ref Cursor ← IO.mkRef {}

private def vocab : Name := `Vocab
private def rulesRoot : Name := `Clauses
private def articles : List String := ["the", "a", "an"]

/-- Words and punctuation. “$250,000”, “8.2” and “27-1661997” are single words. -/
private def tokenize (text : String) : Array String := Id.run do
  let chars := text.toList.toArray
  let isWord := fun (c : Char) => c.isAlphanum || c == '-' || c == '\'' || c == '’' || c == '$'
  let mut out := #[]
  let mut word := ""
  for i in [0:chars.size] do
    let c := chars[i]!
    let digitNext := (chars[i+1]?.map Char.isDigit).getD false
    let digitBefore := i > 0 && chars[i-1]!.isDigit
    if isWord c || ((c == ',' || c == '.') && digitBefore && digitNext) then
      word := word.push c
    else
      if word != "" then out := out.push word
      word := ""
      unless c.isWhitespace do out := out.push (String.singleton c)
  if word != "" then out := out.push word
  let mut split := #[]
  for t in out do
    let n := t.length
    if t.toLower == "its" then
      split := (split.push (t.take 2).toString).push "'s"
    else if n > 2 && (t.endsWith "'s" || t.endsWith "’s") then
      split := (split.push (t.take (n - 2)).toString).push "'s"
    else split := split.push t
  return split

private def stripArticle (words : List String) : List String :=
  match words with
  | first :: rest => if articles.contains first.toLower && !rest.isEmpty then rest else words
  | [] => []

/-- A phrase as the vocabulary stores it: no leading article. -/
private def phraseOf (text : String) : String :=
  let words := (text.splitOn " ").filter (· != "")
  String.intercalate " " (stripArticle words)

/-- Two spellings of one term differ at most in the case of the first letter. -/
private def normal (phrase : String) : String :=
  match phrase.toList with
  | c :: cs => String.ofList (c.toLower :: cs)
  | [] => ""

structure Entry where
  kind : String
  phrase : String
  name : Name
  scope : Option String := none
  sentence : Option Nat := none
  per : Option String := none
  takesAssets : Bool := false
  /-- A status that the text alone defines: it has a condition and no other effect. -/
  bare : Bool := false
  /-- For a kind of thing: the wider kind it belongs to. -/
  narrows : Option String := none
  /-- A term that a sentence defines as “the <kind> who …”. -/
  role : Bool := false
  deriving Inhabited

/-- What stands in a slot `_` of a declared phrase. -/
inductive Filler where
  | intro (category : Entry) (word : String)
  | ref (category : Entry) (word : String)
  | noun (e : Entry)
  | pronoun
  | number (n : Nat)
  | role (e : Entry)
  deriving Inhabited

structure Val where
  per : Option String := none
  attributed : Bool := false
  /-- The quantity as a function of a statement's time, when it is written as one. -/
  direct : Option Lean.Term := none
  build : Lean.Term → CommandElabM Lean.Term

instance : Inhabited Val := ⟨{ build := fun _ => throwError "no value" }⟩

/-- A permission or power that a sentence grants, kept so that other sentences can refer to it. -/
structure Grant where
  signature : String
  force : Name
  /-- When it holds, as a function of the things the sentence names. -/
  holds : Name
  /-- What stands as the actor and in each place of the act: a thing the sentence ranges over, or "". -/
  places : Array String
  keys : Array String
  deriving Inhabited

structure Compile where
  entries : Array Entry
  sentences : Array Recorded
  compiled : List (Nat × Entry) := []
  failed : List Nat := []
  busy : List Nat := []
  announced : List String := []
  toks : Array String := #[]
  pos : Nat := 0
  current : Nat := 0
  fresh : Nat := 0
  /-- The things this sentence ranges over, in the order the text introduces them. -/
  vars : Array (String × Ident × Lean.Term) := #[]
  /-- Where the sentence is being read: the clause, whether “some” and “every” coincide there,
  and the part of the main clause, if it is the main clause. -/
  clause : Nat := 0
  coincide : Bool := false
  role : String := ""
  /-- For each thing introduced: its name, its clause, the word that introduced it, and its position. -/
  notes : Array (String × Nat × String × String) := #[]
  /-- Things referred to from a clause other than the one that introduced them. -/
  referred : List String := []
  /-- Things whose reading no sentence settled. -/
  unsettled : Array (Syntax × String) := #[]
  /-- Which sentence says when each declared status holds. -/
  statusHomes : List (String × Nat) := []
  grants : List String := []
  limits : List (Syntax × String) := []
  /-- Limits read so far: the permission limited, the limit, and the things it ranges over. -/
  limitDefs : List (String × Name × Array (String × Name)) := []
  grantDefs : List Grant := []
  done : List Nat := []
  /-- What the sentence takes for granted about the holders of the roles it names. -/
  extra : Array Lean.Term := #[]

abbrev M := StateRefT Compile CommandElabM

/-! ## Names -/

private def declared (n : Name) : CommandElabM Bool := do
  return (← getEnv).contains ((← getCurrNamespace) ++ n)

private def absolute (src : Syntax) (n : Name) : CommandElabM Lean.Term := do
  return ⟨(mkIdentFrom src (`_root_ ++ (← getCurrNamespace) ++ n)).raw⟩

/-- Where `proviso_vocabulary` declared one of the three vocabularies: this namespace or one that encloses it. -/
private def aliasHome (alias : String) : CommandElabM (Option Name) := do
  let env ← getEnv
  let mut ns ← getCurrNamespace
  repeat
    if env.contains (ns ++ vocab.str alias) then return some (ns ++ vocab.str alias)
    if ns.isAnonymous then break
    ns := ns.getPrefix
  return none

private def typeAlias (src : Syntax) (alias : String) : CommandElabM Lean.Term := do
  let some n ← aliasHome alias
    | throwErrorAt src "no vocabulary is declared: write `proviso_vocabulary <evidence> <acts> <owners>` beside their definitions"
  return ⟨(mkIdentFrom src (`_root_ ++ n)).raw⟩

private def evidenceType (src : Syntax) : CommandElabM Lean.Term := typeAlias src "Evidence"

private def scopedName (scope : Option String) (kind phrase : String) : Name :=
  match scope with
  | some place => (((vocab.str "within").str place).str kind).str phrase
  | none => (vocab.str kind).str phrase

/-- Show a generated term the way a reader would write it. -/
private def plain (ns : Name) (text : String) : String := Id.run do
  let stem := "_root_." ++ toString (ns ++ vocab) ++ "."
  let mut out := ((text.replace "✝" "").replace (stem ++ "term.") "").replace stem ""
  for lead in ["Legislation.Proviso.", "Legislation."] do
    out := out.replace lead ""
  return out

private def introduce (src : Syntax) (trace : Bool) (name : Name) (value : Lean.Term)
    (type : Option Lean.Term := none) : CommandElabM Unit := do
  if trace || proviso.trace.get (← getOptions) then
    let shown := plain (← getCurrNamespace) (toString (← liftCoreM (PrettyPrinter.ppCategory `term value)))
    logInfoAt src m!"{name} := {shown}"
  let id := mkIdentFrom src name
  match type with
  | some t => elabCommand (← `(set_option linter.unusedVariables false in def $id : $t := $value))
  | none => elabCommand (← `(set_option linter.unusedVariables false in def $id := $value))

/-! ## The vocabulary declared beside the text -/

/-- Everything declared so far in this document, read back from the environment. -/
private def declaredEntries : CommandElabM (Array Entry) := do
  let root := (← getCurrNamespace) ++ vocab
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if root.isPrefixOf n then acc.push (n.replacePrefix root .anonymous) else acc
  let mut out := #[]
  for n in names do
    match n with
    | .str (.str (.str .anonymous "party") phrase) "r1" =>
      out := out.push { kind := "party", phrase, name := (vocab.str "party").str phrase }
    | .str (.str .anonymous kind) phrase =>
      if ["asset", "act", "term", "figure", "statement", "category", "status"].contains kind then
        let per := names.findSome? fun m => match m with
          | .str (.str (.str .anonymous "per") occasion) p => if p == phrase then some occasion else none
          | _ => none
        let narrows := names.findSome? fun m => match m with
          | .str (.str (.str .anonymous "narrows") wider) p => if p == phrase then some wider else none
          | _ => none
        let takesAssets := names.contains ((Name.anonymous.str "takes").str phrase)
        let bare := names.contains ((Name.anonymous.str "bare").str phrase)
        out := out.push { kind, phrase, name := (vocab.str kind).str phrase, per, takesAssets, bare, narrows }
    | _ => pure ()
  return out

/-- The constant a short name stands for: `cashBalance` for `Q.cashBalance`. -/
private def shorthand (value : Lean.Term) (alias : String) : CommandElabM (Option Name) := do
  unless value.raw.isIdent do return none
  let some home ← aliasHome alias
    | throwErrorAt value "no vocabulary is declared: write `proviso_vocabulary <evidence> <acts> <owners>` beside their definitions"
  let some info := (← getEnv).find? home | return none
  let some target := info.value?.bind (·.constName?) | return none
  let full := target ++ value.raw.getId
  return if (← getEnv).contains full then some full else none

private def binderTypes : Expr → List Expr
  | .forallE _ d b _ => d :: binderTypes b
  | _ => []

/-- A question with one field needs no field named. -/
private def onlyField (src : Syntax) (question : Name) : CommandElabM (List Expr × Lean.Term) := do
  let some info := (← getEnv).find? question | throwErrorAt src "unknown evidence question"
  let binders := binderTypes info.type
  let some last := binders.getLast? | throwErrorAt src "expected an evidence question"
  let some fieldType := last.constName? | throwErrorAt src "expected an evidence question"
  let some (.inductInfo fields) := (← getEnv).find? fieldType | throwErrorAt src "expected an evidence question"
  let [field] := fields.ctors
    | throwErrorAt src "this question has several fields: write the reading out, for example `Term.read (… .field)`"
  return (binders.dropLast, ⟨(mkIdentFrom src (`_root_ ++ field)).raw⟩)

private def isList (e : Expr) : Bool := e.isAppOf ``List
private def isNat (e : Expr) : Bool := e.isConstOf ``Nat

private def marker (src : Syntax) (name : Name) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdentFrom src name) : Unit := ()))

private def noDuplicate (src : Syntax) (phrase : String) : CommandElabM Unit := do
  for e in ← declaredEntries do
    if normal e.phrase == normal phrase && e.kind != "party" && e.kind != "statement" then
      throwErrorAt src "“{phrase}” is already declared"

/-- `quantity "phrase" := question` or `quantity "phrase" per occasion := question`. -/
private def quantityEdge (phraseStx : StrLit) (occasion : Option Ident) (value : Lean.Term) : CommandElabM Unit := do
  let phrase := phraseOf phraseStx.getString
  noDuplicate phraseStx phrase
  let q ← evidenceType phraseStx
  let kind := if occasion.isSome then "figure" else "term"
  let name := (vocab.str kind).str phrase
  if let some o := occasion then
    marker phraseStx (((vocab.str "per").str (normal o.getId.toString)).str phrase)
  match ← shorthand value "Evidence" with
  | none => introduce phraseStx false name value
  | some question =>
    let c : Lean.Term := ⟨(mkIdentFrom value (`_root_ ++ question)).raw⟩
    let (params, field) ← onlyField value question
    let reading ← match occasion, params with
      | none, [] => `(Legislation.Term.read ($c $field))
      | none, [p] =>
        unless isList p do throwErrorAt value "write the reading out in full"
        marker phraseStx ((vocab.str "takes").str phrase)
        `(fun things => Legislation.Term.read ($c things $field))
      | some _, [n] =>
        unless isNat n do throwErrorAt value "a question asked per statement takes the statement's time"
        `(fun (index : Legislation.Term $q (.quantity .minutes)) =>
            Legislation.Term.readAt index (fun i => $c i $field)
              (Legislation.Signature.authority ($c 0 $field)) (fun _ => rfl) (fun _ => rfl))
      | some _, [p, n] =>
        unless isList p && isNat n do throwErrorAt value "write the reading out in full"
        marker phraseStx ((vocab.str "takes").str phrase)
        `(fun things (index : Legislation.Term $q (.quantity .minutes)) =>
            Legislation.Term.readAt index (fun i => $c things i $field)
              (Legislation.Signature.authority ($c things 0 $field)) (fun _ => rfl) (fun _ => rfl))
      | _, _ => throwErrorAt value "write the reading out in full"
    introduce phraseStx false name reading

private def simpleEdge (kind alias : String) (phraseStx : StrLit) (value : Lean.Term) : CommandElabM Unit := do
  let phrase := phraseOf phraseStx.getString
  noDuplicate phraseStx phrase
  let resolved ← if alias == "" then pure none else shorthand value alias
  match kind, resolved with
  | "statement", some question =>
    let c : Lean.Term := ⟨(mkIdentFrom value (`_root_ ++ question)).raw⟩
    let (_, field) ← onlyField value question
    introduce phraseStx false ((vocab.str kind).str phrase) (← `(Legislation.Term.read ($c $field)))
  | _, some full => introduce phraseStx false ((vocab.str kind).str phrase) ⟨(mkIdentFrom value (`_root_ ++ full)).raw⟩
  | _, none => introduce phraseStx false ((vocab.str kind).str phrase) value

/-! ## Reading one sentence -/

private def here : M Recorded := do
  let st ← get
  return st.sentences[st.current]!

private def oops {α} (msg : MessageData) : M α := do
  throwErrorAt (← here).src msg

private def peek? : M (Option String) := do
  let st ← get
  return st.toks[st.pos]?

private def atEnd : M Bool := return (← peek?).isNone

private def eat (word : String) : M Bool := do
  match ← peek? with
  | some t => if t.toLower == word.toLower then modify (fun st => { st with pos := st.pos + 1 }); return true
              else return false
  | none => return false

private def eatAll (words : List String) : M Bool := do
  let st ← get
  for h : i in [0:words.length] do
    match st.toks[st.pos + i]? with
    | some t => if t.toLower != words[i].toLower then return false
    | none => return false
  modify fun st => { st with pos := st.pos + words.length }
  return true

private def expect (word : String) : M Unit := do
  unless ← eat word do
    let found := match ← peek? with | some t => s!"“{t}”" | none => "the end of the sentence"
    oops m!"expected “{word}”, found {found}"

private def rest : M String := do
  let st ← get
  return String.intercalate " " (st.toks.extract st.pos st.toks.size).toList

private def freshName (stem : String) : M Ident := do
  modify fun st => { st with fresh := st.fresh + 1 }
  return mkIdent (Name.mkSimple s!"{stem}{(← get).fresh}")


private def visibleTo (r : Recorded) (e : Entry) : Bool :=
  match e.scope with
  | none => true
  | some place => r.title == some place || r.inArticle == some place

private def introWords : List String := ["each", "any", "every", "a", "an"]

/-- “the person who …”, “the change that …”: the kind of thing, and where the rest begins. -/
private def roleHead (entries : Array Entry) (toks : Array String) (pos : Nat) : Option (Entry × Nat) := Id.run do
  unless toks[pos]? == some "the" do return none
  let mut found : Option (Entry × Nat) := none
  for e in entries do
    unless e.kind == "category" do continue
    let words := tokenize e.phrase
    if words.isEmpty then continue
    if toks.extract (pos + 1) (pos + 1 + words.size) == words
        && ["who", "that", "which"].contains ((toks[pos + 1 + words.size]?).getD "") then
      if found.all (fun f => (tokenize f.1.phrase).size < words.size) then found := some (e, pos + 2 + words.size)
  return found

/-- “the operating agreement of X” may also be written “X's operating agreement”. -/
private def genitive (words : List String) : Option (List String) :=
  if words.length > 2 && words.drop (words.length - 2) == ["of", "_"] then
    let head := words.take (words.length - 2)
    let cut := (head.reverse.idxOf? "the").map (head.length - 1 - ·)
    match cut with
    | some i => some (head.take i ++ ["_", "'s"] ++ head.drop (i + 1))
    | none => some (["_", "'s"] ++ head)
  else none
private def refWords : List String := ["the", "that", "this"]

/-- A thing the sentence ranges over, at this point: “each company” introduces one, “that company”
or “the same company” refers back, and a longer name may be shortened to its last words
(“a named receiver … that receiver”). “It” is the one thing in play. -/
private def thingAt (st : Compile) (r : Recorded) (pos : Nat) : Option (Filler × Nat) := Id.run do
  let some t := st.toks[pos]? | return none
  let lower := t.toLower
  if lower == "it" then return some (Filler.pronoun, 1)
  if lower == "the" then
    for e in st.entries do
      if e.role && visibleTo r e then
        let words := tokenize e.phrase
        if st.toks.extract (pos + 1) (pos + 1 + words.size) == words then return some (Filler.role e, 1 + words.size)
  let isIntro := introWords.contains lower
  unless isIntro || refWords.contains lower do return none
  let skip := if !isIntro && st.toks[pos + 1]? == some "same" then 2 else 1
  let mut found : Option (Entry × Nat × Nat) := none
  for e in st.entries do
    unless e.kind == "category" && visibleTo r e do continue
    let words := (tokenize e.phrase).toList
    for drop in (if isIntro then [0] else List.range words.length) do
      let tail := words.drop drop
      if tail.isEmpty then continue
      let mut ok := true
      for h : i in [0:tail.length] do
        unless st.toks[pos + skip + i]? == some tail[i] do ok := false
      if ok then
        -- A reference prefers something this sentence has introduced; then the full name; then the longer match.
        let known := st.vars.any (·.1 == normal e.phrase)
        let rank := (if !isIntro && known then 4 else 0) + (if drop == 0 then 2 else 0)
        let better := match found with
          | none => true
          | some (_, n, was) => rank > was || (rank == was && tail.length > n)
        if better then found := some (e, tail.length, rank)
  match found with
  | some (e, n, _) => return some (if isIntro then Filler.intro e t else Filler.ref e t, n + skip)
  | none => return none

/-- The longest phrase of one of these kinds that begins exactly at `start`.
A slot `_` in a declared phrase takes a thing the sentence ranges over
(“each company”, “that company”), a declared party or a declared asset. -/
private partial def best (st : Compile) (r : Recorded) (kinds : List String) (defined slots : Bool) (start : Nat) :
    Option (Entry × Nat × Array Filler) := Id.run do
  let mut found : Option (Entry × Nat × Array Filler) := none
  for e in st.entries do
    unless visibleTo r e && (kinds.contains e.kind || (defined && e.kind == "defined")) do continue
    let written := (tokenize e.phrase).toList
    if written.isEmpty || (!slots && written.contains "_") then continue
    for words in written :: (genitive written).toList do
     let mut pos := start
     let mut ok := true
     let mut fillers := #[]
     let mut first := true
     for w in words do
       unless ok do break
       if w == "_" then
         let ranged := thingAt st r pos
         let article := (st.toks[pos]?.map (fun t => articles.contains t.toLower)).getD false
         let noun : Option (Filler × Nat) :=
           let direct := (best st r ["party", "asset"] false false pos).map fun (n, len, _) => (Filler.noun n, len)
           if article then
             ((best st r ["party", "asset"] false false (pos + 1)).map fun (n, len, _) => (Filler.noun n, len + 1)) <|> direct
           else direct
         let number : Option (Filler × Nat) := st.toks[pos]?.bind fun t =>
           if t != "" && t.all Char.isDigit then t.toNat?.map (fun n => (Filler.number n, 1)) else none
         match ranged <|> noun <|> number with
         | some (f, n) => fillers := fillers.push f; pos := pos + n
         | none => ok := false
       else
         match st.toks[pos]? with
         | some t => if (if first then t.toLower == w.toLower else t == w) then pos := pos + 1 else ok := false
         | none => ok := false
       first := false
     if ok then
       let len := pos - start
       let better := match found with
         | none => true
         | some (b, n, f) => len > n || (len == n && fillers.size < f.size) || (len == n && e.scope.isSome && b.scope.isNone) ||
             (len == n && e.scope == r.title && b.scope != r.title && e.scope.isSome)
       if better then found := some (e, len, fillers)
  return found

/-- The longest declared or defined phrase of one of these kinds at this point, with what fills its slots. -/
private def matchPhrase (kinds : List String) (slots : Bool := true) : M (Option (Entry × Array Filler)) := do
  let st ← get
  let r ← here
  let skip := (st.toks[st.pos]?.map (fun t => articles.contains t.toLower)).getD false
  let found := match (if skip then best st r kinds true slots (st.pos + 1) else none) with
    | some (e, n, f) => some (e, n + 1, f)
    | none => best st r kinds true slots st.pos
  match found with
  | some (e, n, f) => modify (fun st => { st with pos := st.pos + n }); return some (e, f)
  | none => return none

/-- The same, for a phrase that takes nothing in slots. -/
private def matchNoun (kinds : List String) : M (Option Entry) := do
  return (← matchPhrase kinds false).map (·.1)

private def placeOf (r : Recorded) : String :=
  match r.number, r.inArticle with
  | some n, _ => s!"clause {n}"
  | none, some a => s!"Article {a}"
  | none, none => "the document"

/-- The thing a slot holds, if it is one the sentence ranges over. -/
private def fillerKey (f : Filler) : M String := do
  match f with
  | .intro k _ => return normal k.phrase
  | .ref k _ => return normal k.phrase
  | .role e => return "the " ++ e.phrase
  | .pronoun =>
    match ((← get).vars.filter (·.1 != "")).toList with
    | [(key, _, _)] => return key
    | _ => return ""
  | _ => return ""

/-- “has power to”, “has authority to” or “may”. -/
private def powerWords : M (Option Name) := do
  for words in [["has", "power", "to"], ["has", "the", "power", "to"], ["has", "authority", "to"], ["has", "the", "authority", "to"]] do
    if ← eatAll words then return some ``Force.empowered
  if ← eat "may" then return some ``Force.may
  return none

mutual
/-- Compile a sentence that this one depends on, and come back to this one. -/
private partial def compileAside (j : Nat) : M Unit := do
  let saved ← get
  if saved.done.contains j || saved.failed.contains j || saved.busy.contains j || saved.compiled.any (·.1 == j)
      || saved.sentences[j]!.skip then return
  try
    compileSentence j
  catch e =>
    logException e
    modify fun st => { st with failed := j :: st.failed }
  modify fun st => { st with toks := saved.toks, pos := saved.pos, current := saved.current, busy := saved.busy,
                             vars := saved.vars, clause := saved.clause, coincide := saved.coincide, role := saved.role,
                             notes := saved.notes, referred := saved.referred, extra := saved.extra }

/-- “X has power to V” as a condition: whatever the sentences granting that power require. -/
private partial def powerCondition (subject : Lean.Term) (label : String) (force : Name) : M Val := do
  let r ← here
  let shown ← rest
  let some (verb, verbFillers) ← matchPhrase ["act"] | oops m!"no declared act begins “{shown}”"
  unless verb.kind == "act" do oops m!"no declared act begins “{shown}”"
  let mut given : Array Lean.Term := #[subject]
  for f in verbFillers do given := given.push (← fillerTerm f)
  let signature := s!"{label}||{verb.phrase}"
  let granted := fun (st : Compile) => st.grantDefs.filter (fun g => g.signature == signature && g.force == force)
  if (granted (← get)).isEmpty then
    let st ← get
    for j in [0:st.sentences.size] do
      let text := st.sentences[j]!.text
      if text.contains " may " || text.contains " power to " || text.contains " authority to " then compileAside j
  let found := granted (← get)
  if found.isEmpty then oops m!"no sentence grants this: “{label} … {verb.phrase}”"
  let mut whole : Option Lean.Term := none
  for g in found.reverse do
    let mut one ← absolute r.src g.holds
    for key in g.keys do
      match (List.range g.places.size).find? (fun i => g.places[i]! == key) with
      | some i => one ← `($one $(given[i]!))
      | none => oops m!"this depends on “{key}”, which the phrase does not name, so it cannot be used as a condition"
    whole := some (← match whole with
      | some earlier => `(Legislation.Term.either $earlier $one)
      | none => pure one)
  let value := whole.get!
  return { build := fun _ => pure value }

/-- What a limit stated elsewhere requires of the permission this sentence grants. -/
private partial def applyLimit (limit : Name) (ranged : Array (String × Name)) : M Lean.Term := do
  let r ← here
  let st ← get
  let mut body ← absolute r.src limit
  let mut wraps : Array (Ident × Ident) := #[]
  for (key, idName) in ranged do
    let direct := st.vars.find? fun (k, id, _) => if key == "" then k == "" && id.getId == idName else k == key
    match direct with
    | some (_, id, _) => body ← `($body $id)
    | none =>
      let wider := (st.entries.find? fun e => e.kind == "category" && normal e.phrase == key).bind (·.narrows)
      match wider.bind (fun p => st.vars.find? (·.1 == p)) with
      | some (_, wide, _) =>
        let x ← freshName "narrow"
        body ← `($body $x)
        wraps := wraps.push (x, wide)
      | none => oops m!"another sentence limits this for “{key}”, which this sentence does not mention"
  let mut required ← `(Legislation.Proviso.Limit.required $body)
  for (x, wide) in wraps.reverse do
    required ← `(Legislation.Proviso.narrowed (Legislation.Proviso.KindOf.narrow $wide) (fun $x => $required))
  return required

/-- Compile the sentence that defines a term, if it is not compiled yet. -/
private partial def ensureCompiled (j : Nat) : M Entry := do
  if let some (_, e) := (← get).compiled.find? (·.1 == j) then return e
  if (← get).failed.contains j then oops m!"this sentence uses a term whose definition did not compile"
  if (← get).busy.contains j then oops m!"a term is defined in terms of itself"
  let saved ← get
  modify fun st => { st with busy := j :: st.busy }
  try
    compileSentence j
  catch e =>
    logException e
    modify fun st => { st with toks := saved.toks, pos := saved.pos, current := saved.current, vars := saved.vars,
                               clause := saved.clause, coincide := saved.coincide, role := saved.role,
                               notes := saved.notes, referred := saved.referred, extra := saved.extra,
                               busy := saved.busy, failed := j :: st.failed }
    oops m!"this sentence uses a term whose definition did not compile"
  modify fun st => { st with toks := saved.toks, pos := saved.pos, current := saved.current, busy := saved.busy,
                             vars := saved.vars, clause := saved.clause, coincide := saved.coincide, role := saved.role,
                             notes := saved.notes, referred := saved.referred, extra := saved.extra }
  match (← get).compiled.find? (·.1 == j) with
  | some (_, e) => return e
  | none => oops m!"the sentence at {placeOf saved.sentences[j]!} does not define a term"

/-- “(defined in Article XI)” after a term that the text defines later. -/
private partial def resolve (e : Entry) : M Entry := do
  let pointer ← if ← eatAll ["(", "defined", "in"] then do
      let kindWord ← if ← eat "Article" then pure "Article" else if ← eat "clause" then pure "clause"
        else oops m!"expected “Article” or “clause” after “defined in”"
      let some place ← peek? | oops m!"expected where the term is defined"
      modify fun st => { st with pos := st.pos + 1 }
      expect ")"
      pure (some (kindWord, place))
    else pure none
  let some j := e.sentence | do
    if pointer.isSome then oops m!"“{e.phrase}” is declared beside the text, not defined by a sentence"
    return e
  if e.kind != "defined" then return e
  let definer := (← get).sentences[j]!
  if let some (kindWord, place) := pointer then
    let right := if kindWord == "Article" then definer.inArticle == some place else definer.number == some place
    unless right do oops m!"“{e.phrase}” is defined in {placeOf definer}, not in {kindWord} {place}"
    modify fun st => { st with announced := normal e.phrase :: st.announced }
  else if j > (← get).current && !(← get).announced.contains (normal e.phrase) then
    oops m!"“{e.phrase}” is used before it is defined. Say where: “{e.phrase} (defined in {placeOf definer})”, or mark it sorry."
  ensureCompiled j

private partial def partyTerm (e : Entry) (shown : String) : M Lean.Term := do
  let r ← here
  let mut options := #[]
  let mut i := 1
  while ← declared (e.name.str s!"r{i}") do
    options := options.push (← absolute r.src (e.name.str s!"r{i}"))
    i := i + 1
  `(proviso_pick% $(Syntax.mkStrLit shown) [$options,*])

/-- A thing is mentioned again. If that happens outside the clause that introduced it, the thing
cannot be “some …” confined to that clause. -/
private partial def mention (key : String) : M Unit := do
  let st ← get
  if st.notes.any (fun n => n.1 == key && n.2.1 != st.clause) then
    modify fun st => { st with referred := key :: st.referred }

/-- What a slot holds, as a term. “each company” introduces a thing; “that company” refers back to it. -/
private partial def fillerTerm (f : Filler) : M Lean.Term := do
  let r ← here
  match f with
  | .noun e => if e.kind == "party" then partyTerm e e.phrase else absolute r.src e.name
  | .number n => return ⟨(Syntax.mkNumLit (toString n)).raw⟩
  | .role e =>
    -- “the Trustee” is each thing that holds the role; the sentence takes for granted that it does.
    let key := "the " ++ e.phrase
    if let some (_, id, _) := (← get).vars.find? (·.1 == key) then return id
    let some j := e.sentence | oops m!"“{e.phrase}” is not defined by a sentence"
    unless j < (← get).current do oops m!"“the {e.phrase}” is used before the sentence that defines it"
    let st ← get
    unless st.role != "" || st.coincide do
      oops m!"“the {e.phrase}” cannot first be named here: name it in the main clause or in an “if” clause"
    let defined ← ensureCompiled j
    unless defined.kind == "role" do oops m!"“{e.phrase}” does not name a role"
    let some category := st.entries.find? (fun c => c.kind == "category" && some (normal c.phrase) == defined.per)
      | oops m!"“{e.phrase}” names a kind of thing that is not declared"
    let type ← absolute r.src category.name
    let id := mkIdent (Name.mkSimple ((normal e.phrase).replace " " "_"))
    let holds ← absolute r.src defined.name
    let granted ← `($holds $id)
    modify fun st => { st with vars := st.vars.push (key, id, type), extra := st.extra.push granted,
                               notes := st.notes.push (key, st.clause, "the", "holder") }
    return id
  | .pronoun =>
    match ((← get).vars.filter (·.1 != "")).toList with
    | [(key, id, _)] => mention key; return id
    | [] => oops m!"“it” refers to nothing: introduce the thing first, as in “each company”"
    | _ => oops m!"“it” could refer to more than one thing here: name the one meant"
  | .ref k word =>
    match (← get).vars.find? (·.1 == normal k.phrase) with
    | some (key, id, _) => mention key; return id
    | none => oops m!"“{word} {k.phrase}” has not been introduced: write “each {k.phrase}” or “any {k.phrase}” where it first appears"
  | .intro k word =>
    let key := normal k.phrase
    if (← get).vars.any (·.1 == key) then
      oops m!"“{k.phrase}” is already introduced in this sentence: write “that {k.phrase}”"
    let base ← absolute r.src k.name
    let type ← match k.per with
      | none => pure base
      | some owner =>
        match (← get).vars.find? (·.1 == owner) with
        | some (_, id, _) => `($base $id)
        | none =>
          -- “any motion” with no company named ranges over every company's motions.
          let some home := (← get).entries.find? (fun e => e.kind == "category" && normal e.phrase == owner)
            | oops m!"“{k.phrase}” belongs to a {owner}, and no category “{owner}” is declared"
          let id ← fillerTerm (.intro home "any")
          `($base $id)
    let id := mkIdent (Name.mkSimple (key.replace " " "_"))
    modify fun st =>
      let position := if ["each", "every"].contains word.toLower then "stated"
        else if st.role != "" then st.role else if st.coincide then "coincide" else "differ"
      { st with vars := st.vars.push (key, id, type), notes := st.notes.push (key, st.clause, word, position) }
    return id

/-- A party named by a phrase, applied to whatever fills the phrase's slots. -/
private partial def nounValue (e : Entry) (fillers : Array Filler) : M Lean.Term := do
  if fillers.isEmpty then return ← partyTerm e e.phrase
  let mut value ← absolute (← here).src (e.name.str "r1")
  for f in fillers do value ← `($value $(← fillerTerm f))
  return value

/-- A denial turns a position where the readings coincide into one where they differ, and back. -/
private partial def flipFrom (start : Nat) : M Unit :=
  modify fun st => { st with notes := st.notes.mapIdx fun i n =>
    if i < start then n else
      (n.1, n.2.1, n.2.2.1, if n.2.2.2 == "coincide" then "differ" else if n.2.2.2 == "differ" then "coincide" else n.2.2.2) }

private partial def assetList : M (Array (Entry × Lean.Term)) := do
  let r ← here
  let mut out := #[]
  let some first ← matchNoun ["asset"] | oops m!"expected a declared asset, found “{← rest}”"
  out := out.push (first, ← absolute r.src first.name)
  repeat
    let saved := (← get).pos
    let comma ← eat ","
    let and_ ← eat "and"
    unless comma || and_ do break
    match ← matchNoun ["asset"] with
    | some e => if e.kind == "asset" then out := out.push (e, ← absolute r.src e.name)
                else modify (fun st => { st with pos := saved }); break
    | none => modify (fun st => { st with pos := saved }); break
  return out

/-- One quantity: an amount, a declared or defined term, or a figure, with its issuer if the text names one. -/
private partial def atom : M Val := do
  let r ← here
  let q ← evidenceType r.src
  let mut negated := false
  let before := (← get).notes.size
  let mut val : Val ← do
    match ← peek? with
    | none => oops m!"expected a quantity at the end of the sentence"
    | some t =>
      if t.startsWith "$" then
        modify fun st => { st with pos := st.pos + 1 }
        let digits := (t.drop 1).toString.replace "," ""
        let some n := digits.toNat? | oops m!"expected a whole-dollar amount such as $250,000, found {t}"
        pure { build := fun _ => `(Legislation.Proviso.dollars (Q := $q) $(Syntax.mkNumLit (toString n))) }
      else
        let mut matched ← matchPhrase ["term", "figure", "status"]
        if matched.isNone then
          -- “has not been attained” is read as the denial of “has been attained”.
          let st ← get
          if let some k := (List.range 12).find? (fun k => st.toks[st.pos + k]? == some "not") then
            let without := st.toks.extract 0 (st.pos + k) ++ st.toks.extract (st.pos + k + 1) st.toks.size
            modify fun st => { st with toks := without }
            matched ← matchPhrase ["term", "figure", "status"]
            if matched.isSome && (← get).pos ≥ st.pos + k then negated := true
            else
              matched := none
              modify fun now => { now with toks := st.toks, pos := st.pos }
        let some (found, fillers) := matched | oops m!"unknown term at “{← rest}”. Define it in a sentence, declare it beside the text, or mark it sorry."
        let e ← resolve found
        unless ["term", "figure", "status"].contains e.kind do oops m!"“{e.phrase}” is {e.kind}, not a quantity"
        let mut f ← absolute r.src e.name
        let mut args := #[]
        for filler in fillers do args := args.push (← fillerTerm filler)
        if e.kind == "status" then
          -- “X is autonomous” as a condition is whatever the text says confers that status.
          let homes := (← get).statusHomes.filter (·.1 == e.phrase)
          if homes.isEmpty then oops m!"no sentence says when “{e.phrase}” holds"
          let mut whole : Option Lean.Term := none
          for (_, j) in homes.reverse do
            if j == (← get).current then oops m!"“{e.phrase}” is used in the sentence that says when it holds"
            let conferred ← ensureCompiled j
            if conferred.name.isAnonymous then
              oops m!"the sentence at {placeOf (← get).sentences[j]!} is too particular to use “{e.phrase}” as a condition"
            let mut one ← absolute r.src conferred.name
            for a in args do one ← `($one $a)
            whole := some (← match whole with
              | some earlier => `(Legislation.Term.either $earlier $one)
              | none => pure one)
          f := whole.get!
        else
          for a in args do f ← `($f $a)
        let things ← if e.takesAssets then (some <$> (do pure ((← assetList).map (·.2)))) else pure none
        let applied ← match things with
          | some list => `($f [$list,*])
          | none => pure f
        if e.kind == "figure" then pure { per := e.per, direct := some applied, build := fun index => `($applied $index) }
        else pure { build := fun _ => pure applied }
  if negated then
    flipFrom before
    let inner := val
    val := { per := inner.per, build := fun index => do `(Legislation.Term.neg $(← inner.build index)) }
  let marked ← if ← eatAll ["reported", "by"] then pure true else eatAll ["as", "determined", "by"]
  if marked then
    let shown ← rest
    let some who ← matchNoun ["party"] | oops m!"unknown party at “{shown}”"
    let party ← partyTerm who who.phrase
    let wrong := Syntax.mkStrLit s!"“{who.phrase}” is not the declared issuer of this quantity"
    let empty := Syntax.mkStrLit "this quantity reads no evidence, so no party can be said to report it"
    let inner := val
    match inner.direct with
    | some f =>
      let checked ← `(Legislation.Proviso.attributedAt $f $party (by first | rfl | fail $wrong) (by first | rfl | fail $empty))
      val := { per := inner.per, attributed := true, direct := some checked, build := fun index => `($checked $index) }
    | none =>
      val := { per := inner.per, attributed := true, build := fun index => do
        `(Legislation.Proviso.attributed $(← inner.build index) $party
            (by first | rfl | fail $wrong) (by first | rfl | fail $empty)) }
  return val

private partial def merge (a b : Option String) : M (Option String) := do
  match a, b with
  | some x, some y => if x == y then pure a else oops m!"amounts of a {x} and of a {y} are combined"
  | some _, none => pure a
  | none, _ => pure b

/-- “A plus B, less C” deducts C from the whole sum. Other mixtures need a defined term. -/
private partial def sum : M Val := do
  let mut total ← atom
  let mut sawPlus := false
  let mut sawMinus := false
  repeat
    let op ← if ← eat "plus" then pure ``Term.plus else if ← eat "minus" then pure ``Term.minus else break
    if op == ``Term.plus then sawPlus := true else
      if sawMinus then oops m!"more than one “minus”: group the amounts with a defined term"
      sawMinus := true
    if sawPlus && sawMinus then
      oops m!"“plus” and “minus” are mixed: write “A plus B, less C” or group the amounts with a defined term"
    let left := total
    let right ← atom
    total := { per := ← merge left.per right.per,
               build := fun index => do `($(mkIdent op) $(← left.build index) $(← right.build index)) }
  if ← eatAll [",", "less"] then
    let left := total
    let right ← atom
    total := { per := ← merge left.per right.per,
               build := fun index => do `(Legislation.Term.minus $(← left.build index) $(← right.build index)) }
  return total

private partial def occasionPrefix : M (Option (String × Lean.Term)) := do
  unless ← eatAll ["at", "the", "most", "recent"] do return none
  let some found ← matchNoun ["occasion"] | oops m!"unknown kind of statement at “{← rest}”"
  let e ← resolve found
  unless e.kind == "occasion" do oops m!"“{e.phrase}” is not a dated statement"
  expect ","
  return some (normal e.phrase, ← absolute (← here).src e.name)

private partial def atLatest (occasion : String × Lean.Term) (body : Val) : M Val := do
  if let some other := body.per then
    unless other == occasion.1 do oops m!"an amount of a {other} is read at a {occasion.1}"
  let o := occasion.2
  return { build := fun _ => do
    `(Legislation.Proviso.Occasion.atLatest $o $(← body.build (← `(Legislation.Proviso.Occasion.time $o)))) }

private partial def quantityExpr : M Val := do
  match ← occasionPrefix with
  | some occasion => atLatest occasion (← sum)
  | none => sum

private partial def conditionAtom : M Val := do
  if ← eatAll ["it", "is", "false", "that"] then
    let before := (← get).notes.size
    let inner ← conditionAtom
    flipFrom before
    return { per := inner.per, build := fun index => do `(Legislation.Term.neg $(← inner.build index)) }
  let saved := (← get).pos
  if let some (who, whoFillers) ← matchPhrase ["party"] then
    if who.kind == "party" then
      if let some force ← powerWords then
        return ← powerCondition (← nounValue who whoFillers) (normal who.phrase) force
  modify fun st => { st with pos := saved }
  let st ← get
  if let some (f, n) := thingAt st (← here) st.pos then
    modify fun st => { st with pos := st.pos + n }
    if let some force ← powerWords then
      let subject ← fillerTerm f
      return ← powerCondition subject (← fillerKey f) force
  modify fun st => { st with pos := saved }
  if let some who ← matchNoun ["party"] then
    if who.kind == "party" && (← eat "owns") then
      let some thing ← matchNoun ["asset"] | oops m!"expected a declared asset after “owns”"
      let ownerName := (vocab.str "owner").str thing.phrase
      unless ← declared ownerName do oops m!"“{thing.phrase}” has no owner: say who owns it, or write `sorry owner \"{thing.phrase}\"`"
      let r ← here
      let q ← evidenceType r.src
      let ownerType ← typeAlias r.src "Owner"
      let party ← partyTerm who who.phrase
      let owned ← absolute r.src ownerName
      return { build := fun _ => `(Legislation.Proviso.ownedBy (Q := $q) $owned ($party : $ownerType)) }
  modify fun st => { st with pos := saved }
  let left ← sum
  let negated ← eatAll ["does", "not", "exceed"]
  if negated || (← eat "exceed") || (← eat "exceeds") then
    let right ← sum
    let per ← merge left.per right.per
    return { per, build := fun index => do
      let test ← `(Legislation.Term.less $(← right.build index) $(← left.build index))
      if negated then `(Legislation.Term.neg $test) else pure test }
  return left

/-- Conditions joined by “and”, or by “or”. A mixture needs a defined term. -/
private partial def condition (lists : Bool := false) : M Val := do
  let occasion ← occasionPrefix
  let mut items := #[← conditionAtom]
  let mut joiner : Option Name := none
  repeat
    let comma ← if lists then eat "," else pure false
    let op ← if ← eat "and" then pure (some ``Term.both) else if ← eat "or" then pure (some ``Term.either) else pure none
    if op.isNone && !comma then break
    if let some now := op then
      if let some earlier := joiner then
        unless earlier == now do oops m!"“and” and “or” are mixed: group the conditions with a defined term"
      joiner := some now
    items := items.push (← conditionAtom)
  let mut result := items[0]!
  if items.size > 1 then
    let some op := joiner | oops m!"conditions separated by commas need a final “and” or “or”"
    for right in items.extract 1 items.size do
      let left := result
      result := { per := ← merge left.per right.per,
                  build := fun index => do `($(mkIdent op) $(← left.build index) $(← right.build index)) }
  match occasion with
  | some o => atLatest o result
  | none => return result

private partial def plainTerm (v : Val) : M Lean.Term := do
  if let some o := v.per then oops m!"this is an amount of a {o}: say which, for example “at the most recent {o}, …”"
  v.build (← `(Legislation.Term.clock))

private partial def record (e : Entry) : M Unit := do
  modify fun st => { st with compiled := (st.current, e) :: st.compiled }

/-- “a statement by X, as of one time and in US dollars, of A, B and C” -/
private partial def occasionDefinition (phrase : String) (scope : Option String) : M Unit := do
  let r ← here
  let q ← evidenceType r.src
  let shown ← rest
  let some who ← matchNoun ["party"] | oops m!"unknown party at “{shown}”"
  let party ← partyTerm who who.phrase
  unless ← eatAll [",", "as", "of", "one", "time", "and", "in", "US", "dollars", ",", "of"] do
    oops m!"expected “a statement by <party>, as of one time and in US dollars, of <amounts>”"
  let some stated := (← get).entries.find? (fun e => e.kind == "statement" && normal e.phrase == normal phrase)
    | oops m!"nothing says when a {normal phrase} is stated: declare `statement \"{normal phrase}\" := …`"
  let wrong := Syntax.mkStrLit s!"“{who.phrase}” is not the declared issuer of this"
  let empty := Syntax.mkStrLit "this reads no evidence, so no party can be said to state it"
  let mut figures := #[]
  repeat
    let item ← atom
    unless item.per == some (normal phrase) do oops m!"every amount of a {normal phrase} must be declared `per {normal phrase}`"
    let some f := item.direct | oops m!"expected a declared or defined amount of a {normal phrase}"
    figures := figures.push (← if item.attributed then pure f else
      `(Legislation.Proviso.attributedAt $f $party (by first | rfl | fail $wrong) (by first | rfl | fail $empty)))
    let comma ← eat ","
    let and_ ← eat "and"
    unless comma || and_ do break
  let time ← absolute r.src stated.name
  let name := scopedName scope "occasion" phrase
  introduce r.src r.trace name
    (← `(Legislation.Proviso.Occasion.mk $(Syntax.mkStrLit (normal phrase))
          (Legislation.Proviso.attributed $time $party
            (by first | rfl | fail $wrong) (by first | rfl | fail $empty))
          [$figures,*]))
    (some (← `(Legislation.Proviso.Occasion $q)))
  record { kind := "occasion", phrase, name, scope, sentence := some (← get).current }

/-- “X” means …. -/
private partial def definition (scope : Option String) : M Unit := do
  let r ← here
  let q ← evidenceType r.src
  expect "“"
  let mut words := #[]
  repeat
    match ← peek? with
    | some "”" => break
    | some t => words := words.push t; modify fun st => { st with pos := st.pos + 1 }
    | none => oops m!"expected a closing quotation mark"
  expect "”"
  expect "means"
  let _ ← eat ","
  let phrase := String.intercalate " " (stripArticle words.toList)
  if let some (category, after) := roleHead (← get).entries (← get).toks (← get).pos then
    -- “the person who holds the office” is read as “that person holds the office”.
    if category.per.isSome then oops m!"a role cannot be defined for “{category.phrase}”, which belongs to another thing"
    let _ ← fillerTerm (.intro category "each")
    modify fun st => { st with toks := #["that"] ++ tokenize category.phrase ++ st.toks.extract after st.toks.size, pos := 0,
                               coincide := true }
    let holds ← plainTerm (← condition)
    let #[(_, id, type)] := (← get).vars | oops m!"a role is defined by one thing: “the {category.phrase} who …”"
    let name := scopedName scope "role" phrase
    introduce r.src r.trace name (← `(fun ($id : $type) => ($holds : Legislation.Formula $q)))
    record { kind := "role", phrase, name, scope, sentence := some (← get).current, per := some (normal category.phrase) }
  else if ← eatAll ["a", "statement", "by"] then
    occasionDefinition phrase scope
  else
    let start := (← get).pos
    let mut v ← quantityExpr
    unless ← atEnd do
      modify fun st => { st with pos := start, vars := #[] }
      v ← condition
    unless (← get).vars.isEmpty do oops m!"a definition cannot introduce “each …” or “any …”"
    match v.per with
    | none =>
      let name := scopedName scope "term" phrase
      introduce r.src r.trace name (← v.build (← `(Legislation.Term.clock)))
      record { kind := "term", phrase, name, scope, sentence := some (← get).current }
    | some o =>
      let name := scopedName scope "figure" phrase
      let index ← freshName "at"
      let value ← match v.direct with
        | some f => pure f
        | none => `(fun ($index : Legislation.Term $q (.quantity .minutes)) => $(← v.build index))
      introduce r.src r.trace name value
      record { kind := "figure", phrase, name, scope, sentence := some (← get).current, per := some o }

/-- “X owns A and B.” -/
private partial def ownership (who : Entry) : M Unit := do
  let r ← here
  let ownerType ← typeAlias r.src "Owner"
  let party ← partyTerm who who.phrase
  for (e, thing) in ← assetList do
    let name := (vocab.str "owner").str e.phrase
    if ← declared name then oops m!"“{e.phrase}” already has an owner"
    introduce r.src r.trace name
      (← `(Legislation.Proviso.Owned.mk $thing (Legislation.Proviso.Decided.known ($party : $ownerType))))

private partial def validEin (s : String) : Bool :=
  match s.splitOn "-" with
  | [a, b] => a.length == 2 && b.length == 7 && (a ++ b).toList.all Char.isDigit
  | _ => false

/-- A rule or a limit that ranges over the things its sentence introduced. -/
private partial def ranging (body type : Lean.Term) : M (Lean.Term × Option Lean.Term) := do
  let vars := (← get).vars
  if vars.isEmpty then return (body, some type)
  let mut value ← `(($body : $type))
  for (_, id, ty) in vars.reverse do value ← `(fun ($id : $ty) => $value)
  return (value, none)

private partial def homeOf (r : Recorded) : String :=
  match r.title, r.inArticle with
  | some title, _ => title
  | none, some a => "Article " ++ a
  | none, none => "the document"

/-- Conditions after the main clause: “if C”, “when C”, “while C”, “unless C”, and “only when C”. -/
private partial def trailing (conditions : Array Lean.Term) : M (Array Lean.Term × Option Lean.Term) := do
  let mut conditions := conditions
  let mut required : Option Lean.Term := none
  repeat
    if (← eat "if") || (← eat "when") || (← eat "while") then
      modify fun st => { st with clause := st.clause + 10, coincide := true, role := "" }
      conditions := conditions.push (← plainTerm (← condition true))
    else if (← eatAll ["only", "when"]) || (← eatAll ["only", "while"]) then
      modify fun st => { st with clause := st.clause + 10, coincide := false, role := "" }
      required := some (← plainTerm (← condition true))
    else if ← eat "unless" then
      let _ ← eat ","
      modify fun st => { st with clause := st.clause + 10, coincide := false, role := "" }
      conditions := conditions.push (← `(Legislation.Term.neg $(← plainTerm (← condition true))))
    else break
  unless ← atEnd do oops m!"the sentence continues past what was understood: “{← rest}”"
  return (conditions, required)

private partial def allOf (conditions : Array Lean.Term) : M Lean.Term := do
  let q ← evidenceType (← here).src
  let mut guard ← `((Legislation.Term.literal true : Legislation.Formula $q))
  if let some first := conditions[0]? then
    guard := first
    for c in conditions.extract 1 conditions.size do guard ← `(Legislation.Term.both $guard $c)
  return guard

/-- Which reading each “a”, “an” or “any” in the sentence has. A thing mentioned again in another
clause is every such thing. Otherwise the position decides: where “some” and “every” make the same
statement there is nothing to choose; where they differ and nothing settles it, the rule is left
unable to establish anything. Returns the unknown to add to the rule, if any. -/
private partial def settle (name : Name) (objects : String) : M (Option Lean.Term) := do
  let r ← here
  let st ← get
  let q ← evidenceType r.src
  let mut lines : Array String := #[]
  let mut open_ : Array String := #[]
  for (key, _, word, position) in st.notes do
    let position := if position == "object" then objects else position
    let reading :=
      if position == "stated" then "every, as written"
      else if position == "holder" then "each one who holds the role"
      else if st.referred.contains key then "every: mentioned again in another clause"
      else if position == "coincide" then "some or every: the same statement here"
      else if position == "subject" then "every, by convention: the subject of a rule"
      else if position == "permitted" then "every, by convention: what a permission covers"
      else "unsettled"
    lines := lines.push s!"{key}: {reading}"
    if reading == "unsettled" then open_ := open_.push s!"“{word.toLower} {key}”: some {key}, or every {key}"
  if r.trace && !lines.isEmpty then
    logInfoAt r.src m!"readings {name} := {"; ".intercalate lines.toList}"
  if open_.isEmpty then return none
  let label := "; ".intercalate open_.toList
  modify fun st => { st with unsettled := st.unsettled.push (r.src, label) }
  return some (← `((Legislation.Term.gap "unsettled" $(Syntax.mkStrLit label) : Legislation.Formula $q)))

/-- “[Once C,] X is S [when C].” The status holds when the conditions do. -/
private partial def statusTail (status : Entry) (fillers : Array Filler) (leading : Array Lean.Term) : M Unit := do
  let r ← here
  let q ← evidenceType r.src
  let acts ← typeAlias r.src "Action"
  let mut holder ← absolute r.src status.name
  let leads := (tokenize status.phrase)[0]? == some "_"
  for h : i in [0:fillers.size] do
    modify fun st => { st with clause := 0, role := if i == 0 && leads then "subject" else "object" }
    let filled ← fillerTerm fillers[i]
    unless status.bare do holder ← `($holder $filled)
  let general := leading.isEmpty && fillers.all (fun f => match f with | .intro _ _ => true | _ => false)
  let subjects := (← get).vars.size
  let (conditions, required) ← trailing leading
  if required.isSome then oops m!"“only when” limits a permission, not a status"
  let ruleName := (rulesRoot.str (homeOf r)).str s!"s{r.index}"
  let doubt ← settle ruleName "differ"
  let guard ← allOf (conditions ++ (← get).extra ++ doubt.toArray)
  let cite := Syntax.mkStrLit (r.number.getD (r.inArticle.getD ""))
  unless status.bare do
    let (value, type) ← ranging (← `(Legislation.Rule.mk $cite $guard Legislation.Force.countsAs $holder .unspecified none))
      (← `(Legislation.Rule $q $acts))
    introduce r.src r.trace ((rulesRoot.str (homeOf r)).str s!"s{r.index}") value type
  let mut whenName := Name.anonymous
  if general && (← get).vars.size == subjects then
    whenName := ((vocab.str "when").str status.phrase).str s!"c{(← get).current}"
    let mut holds ← `(($guard : Legislation.Formula $q))
    for (_, id, ty) in (← get).vars.reverse do holds ← `(fun ($id : $ty) => $holds)
    introduce r.src (status.bare && r.trace) whenName holds
  else if status.bare then
    oops m!"“{status.phrase}” is defined by the text, so the sentence must be general: begin with the thing, as in “A company … when …”"
  record { kind := "status", phrase := status.phrase, name := whenName, sentence := some (← get).current }

/-- “[If C,] X must V [object] [and V] [if C] [only when C] [unless C].” -/
private partial def modalSentence : M Unit := do
  let r ← here
  let q ← evidenceType r.src
  let acts ← typeAlias r.src "Action"
  let mut conditions : Array Lean.Term := #[]
  if (← eat "If") || (← eat "Once") || (← eat "When") then
    modify fun st => { st with clause := 1, coincide := true, role := "" }
    conditions := conditions.push (← plainTerm (← condition))
    expect ","
  modify fun st => { st with clause := 0, coincide := false, role := "" }
  let saved ← get
  if let some (status, fillers) ← matchPhrase ["status"] then
    if status.kind == "status" then
      statusTail status fillers conditions
      return
  modify fun st => { st with pos := saved.pos, vars := saved.vars, notes := saved.notes, referred := saved.referred, extra := saved.extra,
                             clause := 0, coincide := false, role := "subject" }
  let shown ← rest
  let form := "Supported: “X” means …; X owns …; [If C,] [only] X must / must not / may / has power to … [if C] [only when C] [unless C]; X is S when C."
  let only ← eat "only"
  let subjectAt := (← get).pos
  let asParty := (← matchPhrase ["party"]).filter (·.1.kind == "party")
  let (party, label, subjectKey, named) ← match asParty with
    | some (who, whoFillers) => pure (← nounValue who whoFillers, normal who.phrase, "", whoFillers.isEmpty)
    | none =>
      modify fun st => { st with pos := subjectAt }
      let st ← get
      match thingAt st r st.pos with
      | some (f, n) =>
        modify fun st => { st with pos := st.pos + n }
        let term ← fillerTerm f
        let key ← fillerKey f
        pure (term, key, key, false)
      | none => oops m!"sentence form not recognized at “{shown}”. {form}"
  let alone ← eat "alone"
  let exclusive := only || alone
  let force ←
    if ← eatAll ["must", "not"] then pure ``Force.mustNot
    else if ← eatAll ["shall", "not"] then pure ``Force.mustNot
    else if ← eat "must" then pure ``Force.must
    else if ← eat "shall" then pure ``Force.must
    else match ← powerWords with
      | some force => pure force
      | none => oops m!"expected “must”, “must not”, “may” or “has power to” after “{label}”, found “{← rest}”"
  if exclusive then
    unless force == ``Force.may || force == ``Force.empowered do
      oops m!"“only” and “alone” go with “may” or “has power to”"
    unless named do oops m!"“only” and “alone” need a named party"
  let stops := ["if", "when", "while", "only", "unless", "and"]
  let rec explicitNames : Expr → List Name
    | .forallE n _ b info => (if info == .default then [n] else []) ++ explicitNames b
    | _ => []
  let mut actions : Array (Lean.Term × Array Lean.Term × String × Array String) := #[]
  let mut amount ← `(none)
  repeat
    let verbStart ← rest
    let some (verb, verbFillers) ← matchPhrase ["act"] | oops m!"no declared act begins “{verbStart}”"
    unless verb.kind == "act" do oops m!"no declared act begins “{verbStart}”"
    let act ← absolute r.src verb.name
    let objectStart := (← get).pos
    modify fun st => { st with clause := 0, role := "object" }
    let mut args : Array Lean.Term := #[]
    let mut places : Array String := #[subjectKey]
    for filler in verbFillers do
      args := args.push (← fillerTerm filler)
      places := places.push (← fillerKey filler)
    if ← eatAll ["this", "clause"] then
      let some title := r.title | oops m!"“this clause” is used outside a clause"
      args := args.push ⟨(Syntax.mkStrLit title).raw⟩
    else if (← peek?).any (fun t => !stops.contains t.toLower) then
      let what ← plainTerm (← quantityExpr)
      unless ← eat "to" do oops m!"expected “{verb.phrase} <amount> to <name> (EIN nn-nnnnnnn)” or “{verb.phrase} this clause”"
      repeat
        match ← peek? with
        | some "(" => break
        | some _ => modify fun st => { st with pos := st.pos + 1 }
        | none => oops m!"identify the payee: <name> (EIN nn-nnnnnnn)"
      unless ← eatAll ["(", "EIN"] do oops m!"identify the payee: <name> (EIN nn-nnnnnnn)"
      let some ein ← peek? | oops m!"identify the payee: <name> (EIN nn-nnnnnnn)"
      unless validEin ein do oops m!"an EIN has the form nn-nnnnnnn"
      modify fun st => { st with pos := st.pos + 1 }
      expect ")"
      args := args.push ⟨(Syntax.mkStrLit ein).raw⟩
      amount ← `(some $what)
    let st ← get
    let signature := s!"{label}|{String.intercalate " " (st.toks.extract objectStart st.pos |>.toList)}|{verb.phrase}"
    -- What the act still takes is not named in the text: the rule holds for each value of it.
    let some info := (← getEnv).find? ((← getCurrNamespace) ++ verb.name) | oops m!"unknown act"
    for n in (explicitNames info.type).drop (1 + args.size) do
      let id := mkIdent (Name.mkSimple (n.eraseMacroScopes.toString))
      args := args.push ⟨id.raw⟩
      unless (← get).vars.any (fun v => v.2.1.getId == id.getId) do
        let hole ← `(_)
        modify fun st => { st with vars := st.vars.push ("", id, hole) }
    actions := actions.push (act, args, signature, places)
    if ← eat "and" then
      let _ ← eat "to"
    else break
  let (conditions', required) ← trailing conditions
  let objects := if force == ``Force.mustNot then "coincide" else if force == ``Force.must then "differ" else "permitted"
  let doubt ← settle ((rulesRoot.str (homeOf r)).str s!"s{r.index}") objects
  let grants := force == ``Force.may || force == ``Force.empowered
  let cite := Syntax.mkStrLit (r.number.getD (r.inArticle.getD ""))
  let mut suffix := ""
  for (act, args, signature, places) in actions do
    let name := (rulesRoot.str (homeOf r)).str s!"s{r.index}{suffix}"
    suffix := if suffix == "" then "b" else String.singleton (Char.ofNat (suffix.front.toNat + 1))
    let mut action ← `($act $party)
    for a in args do action ← `($action $a)
    match required with
    | some only =>
      unless conditions'.isEmpty do oops m!"“only when” states a limit: put other conditions in the sentence that grants the permission"
      if exclusive then oops m!"“only” and “alone” belong in the sentence that grants the permission"
      if (← get).grantDefs.any (·.signature == signature) then
        oops m!"this limit was read after the permission it limits; state the limit without referring to that permission"
      let only ← match doubt with
        | some unknown => `(Legislation.Term.both $only $unknown)
        | none => pure only
      let (value, type) ← ranging (← `(Legislation.Proviso.Limit.mk $cite $only $(mkIdent force) $action))
        (← `(Legislation.Proviso.Limit $q $acts))
      introduce r.src r.trace name value type
      let ranged := (← get).vars.map fun (key, id, _) => (key, id.getId)
      modify fun st => { st with limits := (r.src, signature) :: st.limits,
                                 limitDefs := (signature, name, ranged) :: st.limitDefs }
    | none =>
      -- A limit that another sentence states is part of what this one grants.
      let mut all := conditions'
      if grants then
        for (limited, limit, ranged) in (← get).limitDefs.reverse do
          if limited == signature then all := all.push (← applyLimit limit ranged)
      let guard ← allOf (all ++ (← get).extra ++ doubt.toArray)
      let (value, type) ← ranging (← `(Legislation.Rule.mk $cite $guard $(mkIdent force) $action .unspecified $amount))
        (← `(Legislation.Rule $q $acts))
      introduce r.src r.trace name value type
      unless force == ``Force.mustNot do modify fun st => { st with grants := signature :: st.grants }
      if grants then
        let things := (← get).vars.filter (·.1 != "")
        let mut holds ← `(($guard : Legislation.Formula $q))
        for (_, id, ty) in things.reverse do holds ← `(fun ($id : $ty) => $holds)
        elabCommand (← `(set_option linter.unusedVariables false in
          def $(mkIdentFrom r.src (name.str "granted")) := $holds))
        modify fun st => { st with grantDefs :=
          { signature, force, holds := name.str "granted", places, keys := things.map (·.1) } :: st.grantDefs }
      if exclusive then
        -- “Only X may …”: for everyone else the act is forbidden, or beyond their power.
        let other := mkIdent `other
        let mut theirs ← `($act $other)
        for a in args do theirs ← `($theirs $a)
        let apart ← `(Legislation.Term.literal (decide ($other ≠ $party)))
        let barred := if force == ``Force.may then ``Force.mustNot else ``Force.unable
        let rest ← allOf (conditions' ++ (← get).extra ++ #[apart] ++ doubt.toArray)
        let before := (← get).vars
        let hole ← `(_)
        modify fun st => { st with vars := st.vars.push ("", other, hole) }
        let (value, type) ← ranging (← `(Legislation.Rule.mk $cite $rest $(mkIdent barred) $theirs .unspecified none))
          (← `(Legislation.Rule $q $acts))
        modify fun st => { st with vars := before }
        introduce r.src r.trace (name.str "others") value type

/-- Read one sentence. While it is being read it is busy; once read it is done. -/
private partial def compileSentence (i : Nat) : M Unit := do
  modify fun st => { st with busy := i :: st.busy }
  readSentence i
  modify fun st => { st with done := i :: st.done }

private partial def readSentence (i : Nat) : M Unit := do
  let r := (← get).sentences[i]!
  let text := r.text.trimAscii.copy
  unless text.endsWith "." do throwErrorAt r.src "expected a final period"
  modify fun st => { st with toks := (tokenize text).pop, pos := 0, current := i, vars := #[],
                             clause := 0, coincide := false, role := "", notes := #[], referred := [], extra := #[] }
  let mut scope : Option String := none
  if ← eatAll ["For", "purposes", "of", "this", "article", ","] then
    let some a := r.inArticle | oops m!"“this article” is used outside an article"
    scope := some a
  else if ← eatAll ["For", "purposes", "of", "this", "clause", ","] then
    let some t := r.title | oops m!"“this clause” is used outside a clause"
    scope := some t
  if (← peek?) == some "“" then
    definition scope
  else
    if scope.isSome then oops m!"“For purposes of …” introduces a definition"
    let saved := (← get).pos
    if let some who ← matchNoun ["party"] then
      if who.kind == "party" && (← eat "owns") then
        ownership who
        unless ← atEnd do oops m!"the sentence continues past what was understood: “{← rest}”"
        return
    modify fun st => { st with pos := saved }
    if let some (subject, fillers) ← matchPhrase ["party"] then
      if subject.kind == "party" && (← eat "is") then
        if let some (other, otherFillers) ← matchPhrase ["party"] then
          if other.kind == "party" && (← atEnd) then
            let left ← nounValue subject fillers
            let right ← nounValue other otherFillers
            unless (← get).vars.isEmpty do oops m!"this form states one fact: name the party, not “each …”"
            let name := mkIdentFrom r.src ((rulesRoot.str (homeOf r)).str s!"s{r.index}")
            let wrong := Syntax.mkStrLit "the declaration beside the text does not agree with this sentence"
            let fact ← `(Legislation.Proviso.SameAs $left $right)
            if r.trace then
              let shown := plain (← getCurrNamespace) (toString (← liftCoreM (PrettyPrinter.ppCategory `term fact)))
              logInfoAt r.src m!"{name.getId} := {shown}"
            elabCommand (← `(theorem $name : $fact := by first | exact rfl | exact (by decide) | fail $wrong))
            return
    modify fun st => { st with pos := saved, vars := #[] }
    modalSentence
    return
  unless ← atEnd do oops m!"the sentence continues past what was understood: “{← rest}”"
end

/-- The terms that sentences define, found before anything is compiled. -/
private def prescan (sentences : Array Recorded) (declaredSoFar : Array Entry) : CommandElabM (Array Entry) := do
  let mut out := declaredSoFar
  for h : i in [0:sentences.size] do
    let r := sentences[i]
    let toks := tokenize r.text
    let (scope, start) :=
      if (toks.extract 0 6).toList == ["For", "purposes", "of", "this", "article", ","] then (r.inArticle, 6)
      else if (toks.extract 0 6).toList == ["For", "purposes", "of", "this", "clause", ","] then (r.title, 6)
      else (none, 0)
    unless toks[start]? == some "“" do continue
    let words := (toks.extract (start + 1) toks.size).toList.takeWhile (· != "”")
    let phrase := String.intercalate " " (stripArticle words)
    if phrase == "" then continue
    if out.any (fun e => normal e.phrase == normal phrase && e.scope == scope && e.kind != "party" && e.kind != "statement") then
      let wider := if scope.isNone then " A second definition must be narrower: “For purposes of this article, …”." else ""
      logErrorAt r.src m!"“{phrase}” is already defined.{wider}"
      continue
    let means := start + words.length + 2
    let body := if toks[means + 1]? == some "," then means + 2 else means + 1
    out := out.push { kind := "defined", phrase, name := .anonymous, scope, sentence := some i,
                      role := (roleHead out toks body).isSome }
  return out

/-- “(a) text;”, “(b) text; and”, “(c) text.”: the text, and the word that joins it to the next item. -/
private def letteredItem (text : String) : Option (String × Option String) :=
  if !text.startsWith "(" then none else
  match (text.drop 1).toString.splitOn ") " with
  | label :: first :: more =>
    if label == "" || label.length > 4 || !label.all Char.isAlpha then none else
    let body := ") ".intercalate (first :: more)
    let cut := fun (n : Nat) => (body.take (body.length - n)).toString
    if body.endsWith "; and" then some (cut 5, some "and")
    else if body.endsWith "; or" then some (cut 4, some "or")
    else if body.endsWith ";" || body.endsWith "." then some (cut 1, none)
    else none
  | _ => none

/-- “1. To bind the company.” -/
private def numberedItem (text : String) : Option (String × Option String) :=
  let parts := text.splitOn ". To "
  if parts.length > 1 && parts.head!.all Char.isDigit && parts.head! != "" then
    some (". To ".intercalate parts.tail, none)
  else none

private def capitalized (text : String) : String :=
  match text.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => ""

/-- A sentence that ends in a colon introduces a list, and the list is read back into sentences.

* “X has the following powers: 1. To A. 2. To B.” Each item is read as “X has power to A.”
* “Each of the following is a reserved matter: (a) retaining the manager; (b) ….” Each item takes
  the place of “each of the following”, giving one sentence per item.
* “X may act if: (a) C; (b) D; and (c) E.” The items are the conditions of one sentence, joined
  by the “and” or “or” that closes the item before the last. -/
private def readLists (sentences : Array Recorded) : CommandElabM (Array Recorded) := do
  let mut out := #[]
  let mut i := 0
  while i < sentences.size do
    let r := sentences[i]!
    let text := r.text.trimAscii.copy
    let powers := text.endsWith " has the following powers:" || text.endsWith " has the following powers."
    unless text.endsWith ":" || powers do
      out := out.push r
      i := i + 1
      continue
    let stem := (text.take (text.length - 1)).toString
    let mut items : Array (Recorded × String × Option String) := #[]
    let mut j := i + 1
    while j < sentences.size do
      let next := sentences[j]!
      unless next.title == r.title && next.inArticle == r.inArticle do break
      let line := next.text.trimAscii.copy
      match (if powers then numberedItem line else letteredItem line) with
      | some (body, joiner) => items := items.push (next, body, joiner)
      | none => break
      j := j + 1
    out := out.push { r with skip := true }
    i := j
    if items.isEmpty then
      logErrorAt r.src (if powers then "no numbered items follow “the following powers”" else "no lettered items follow the colon: “(a) …;”")
      continue
    if powers then
      let holder := (stem.take (stem.length - " has the following powers".length)).toString
      for (item, body, _) in items do
        out := out.push { item with text := holder ++ " has power to " ++ body }
      continue
    let around := match stem.splitOn "each of the following" with
      | [before, after] => some (before, after)
      | _ => match stem.splitOn "Each of the following" with
        | ["", after] => some ("", after)
        | _ => none
    if let some (before, after) := around then
      for (item, body, _) in items do
        out := out.push { item with text := (if before == "" then capitalized body else before ++ body) ++ after ++ "." }
      continue
    if ["if", "when", "while", "unless"].any (fun w => stem.endsWith (" " ++ w)) then
      let bodies := items.map (·.2.1)
      let joined ← if items.size == 1 then pure bodies[0]! else do
        let some joiner := items[items.size - 2]!.2.2
          | logErrorAt items[items.size - 2]!.1.src "the item before the last must end “; and” or “; or”"
            continue
        let front := bodies.extract 0 (bodies.size - 1)
        pure (if items.size == 2 then s!"{front[0]!} {joiner} {bodies[1]!}"
              else ", ".intercalate front.toList ++ s!", {joiner} {bodies[bodies.size - 1]!}")
      out := out.push { r with text := stem ++ " " ++ joined ++ ".", skip := false }
      for (item, _, _) in items do out := out.push { item with skip := true }
      continue
    logErrorAt r.src "a colon introduces a list: “… has the following powers:”, “each of the following …:”, or conditions after “if:”, “when:”, “while:” or “unless:”"
  -- Sentences are numbered as they are read: a list of conditions is one sentence, and the line
  -- that introduces a list of items is none.
  let mut counts : List (String × Nat) := []
  let mut numbered := #[]
  for r in out do
    if r.skip then
      numbered := numbered.push r
      continue
    let home := homeOf r
    let n := ((counts.find? (·.1 == home)).map (·.2)).getD 0 + 1
    counts := (home, n) :: counts.filter (·.1 != home)
    numbered := numbered.push { r with index := n }
  return numbered

/-! ## Commands -/

private def currentArticle : CommandElabM (Option String) := do
  let known := (← cursor.get).opened
  for scope in (← getScopes) do
    if known.contains scope.header then return some scope.header
  return none

private def currentClause : CommandElabM (Option (String × String)) := do
  match (← cursor.get).within, ← currentArticle with
  | some (a, number, title), some here => return if a == here then some (number, title) else none
  | _, _ => return none

/-- `proviso_vocabulary Q Effect Owner` names the evidence questions, the acts and the owners that
documents in this namespace draw on. It belongs beside their definitions. -/
elab "proviso_vocabulary " q:ident acts:ident owners:ident : command => do
  for (name, value) in [("Evidence", q), ("Action", acts), ("Owner", owners)] do
    let full ← liftCoreM (realizeGlobalConstNoOverloadWithInfo value)
    let target := mkIdentFrom value (`_root_ ++ full)
    elabCommand (← `(abbrev $(mkIdentFrom value (vocab.str name)) : Type := $target))

/-- `party "the office" := Actor.office, Issuer.office`: one noun, in each role it plays. -/
scoped syntax (name := partyDecl) "party " str " := " term,+ : command
@[command_elab partyDecl] def elabPartyDecl : CommandElab := fun stx => do
  let phraseStx : StrLit := ⟨stx[1]⟩
  let phrase := phraseOf phraseStx.getString
  if (← declaredEntries).any (fun e => normal e.phrase == normal phrase) then
    throwErrorAt phraseStx "“{phrase}” is already declared"
  let mut i := 1
  for value in stx[3].getSepArgs do
    introduce phraseStx false (((vocab.str "party").str phrase).str s!"r{i}") ⟨value⟩
    i := i + 1

scoped elab "asset " phrase:str " := " value:term : command => simpleEdge "asset" "" phrase value
scoped elab "act " phrase:str " := " value:term : command => simpleEdge "act" "Action" phrase value
scoped elab "statement " phrase:str " := " value:term : command => simpleEdge "statement" "Evidence" phrase value
/-- `status "_ is autonomous" := autonomous`: something the text says a thing is, when a condition holds. -/
scoped elab "status " phrase:str " := " value:term : command => simpleEdge "status" "Action" phrase value
/-- `status "_'s launch agreement is in effect"`, with no value: a condition that a sentence of the text defines. -/
scoped elab "status " phraseStx:str : command => do
  let phrase := phraseOf phraseStx.getString
  noDuplicate phraseStx phrase
  marker phraseStx ((vocab.str "status").str phrase)
  marker phraseStx ((vocab.str "bare").str phrase)

/-- `category "company" := Principal` names a kind of thing that a sentence can range over:
“each company … that company”. `category "motion" of company := Motion` is a kind that belongs to another.
`category "migration" kind of change := Migration` is a narrower kind: it needs `KindOf Migration Change`. -/
scoped syntax (name := categoryDecl) "category " str (&"kind")? (&"of" ident)? " := " term : command
@[command_elab categoryDecl] def elabCategoryDecl : CommandElab := fun stx => do
  let phraseStx : StrLit := ⟨stx[1]⟩
  let phrase := phraseOf phraseStx.getString
  noDuplicate phraseStx phrase
  let narrower := !stx[2].isNone
  if narrower && stx[3].isNone then throwErrorAt phraseStx "say what it is a kind of: `category \"migration\" kind of change := …`"
  unless stx[3].isNone do
    marker phraseStx (((vocab.str (if narrower then "narrows" else "per")).str (normal stx[3][1].getId.toString)).str phrase)
  let value : Lean.Term := ⟨stx[5]⟩
  if proviso.trace.get (← getOptions) then logInfoAt phraseStx m!"{(vocab.str "category").str phrase} := {value}"
  elabCommand (← `(abbrev $(mkIdentFrom phraseStx ((vocab.str "category").str phrase)) := $value))

scoped syntax (name := quantityDecl) "quantity " str (&"per" ident)? " := " term : command
/-- The same, for something that is true or false. -/
scoped syntax (name := conditionDecl) "condition " str (&"per" ident)? " := " term : command
@[command_elab quantityDecl, command_elab conditionDecl] def elabQuantityDecl : CommandElab := fun stx => do
  let occasion : Option Ident := if stx[2].isNone then none else some ⟨stx[2][1]⟩
  quantityEdge ⟨stx[1]⟩ occasion ⟨stx[4]⟩

/-- `sorry owner "asset"` leaves an owner undecided. `sorry "term" : type` leaves a term undecided. -/
scoped elab "sorry " &"owner " phraseStx:str : command => do
  let phrase := phraseOf phraseStx.getString
  let some thing := (← declaredEntries).find? (fun e => e.kind == "asset" && normal e.phrase == normal phrase)
    | throwErrorAt phraseStx "unknown asset “{phrase}”"
  let owner ← typeAlias phraseStx "Owner"
  introduce phraseStx false ((vocab.str "owner").str thing.phrase)
    (← `(Legislation.Proviso.Owned.mk $(← absolute phraseStx thing.name)
          (Legislation.Proviso.HasUndecided.undecided $phraseStx : Legislation.Proviso.Decided $owner)))
scoped elab "sorry " phraseStx:str " : " type:term : command => do
  let phrase := phraseOf phraseStx.getString
  noDuplicate phraseStx phrase
  introduce phraseStx false ((vocab.str "term").str phrase)
    (← `(Legislation.Proviso.HasUndecided.undecided $phraseStx)) (some type)

/-- `sorry "sentence"` keeps a sentence of the document that is not compiled yet. -/
scoped elab "sorry " text:str : command => do
  if proviso.strict.get (← getOptions) then
    throwErrorAt text "this article is in strict mode: its text must compile as written, without `sorry`"
  let home ← getCurrNamespace
  cursor.modify fun c => { c with pending := c.pending.push text.getString, home }

/-- An article is a Lean section of the same name, so `end VIII` closes it. -/
scoped syntax (name := articleHeader) "article " ident str (" mode " &"strict")? : command
@[command_elab articleHeader] def elabArticleHeader : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  cursor.modify fun c => { c with opened := name.getId.toString :: c.opened, within := none }
  elabCommand (← `(section $name))
  unless stx[3].isNone do elabCommand (← `(set_option proviso.strict true))

/-- A clause is known by its title. Its number is for citation and may change. -/
scoped elab "clause " number:scientific title:str : command => do
  let some a ← currentArticle | throwErrorAt number "a clause belongs to an article"
  let c ← cursor.get
  if c.counts.any (·.1 == title.getString) then throwErrorAt title "two clauses share the title “{title.getString}”"
  cursor.set { c with within := some (a, (number.raw.reprint.getD "").trimAscii.copy, title.getString) }

private def keep (src : Syntax) (text : String) (origin : Origin) : CommandElabM Unit := do
  let inArticle ← currentArticle
  let inClause ← currentClause
  let home := match inClause, inArticle with
    | some (_, title), _ => title
    | none, some a => "Article " ++ a
    | none, none => "the document"
  let c ← cursor.get
  let index := ((c.counts.find? (·.1 == home)).map (·.2)).getD 0 + 1
  let trace := proviso.trace.get (← getOptions)
  let home' ← getCurrNamespace
  cursor.set { c with
    home := home'
    counts := (home, index) :: c.counts.filter (·.1 != home)
    sentences := c.sentences.push
      { src, text, inArticle, number := inClause.map (·.1), title := inClause.map (·.2), index, origin, trace } }

private def refuseInStrict (src : Syntax) (what : String) : CommandElabM Unit := do
  if proviso.strict.get (← getOptions) then
    throwErrorAt src "this article is in strict mode: its text must compile as written, without {what}"

/-- A sentence of the document. -/
scoped syntax (name := plainSentence) str : command
/-- The original text, and what is compiled in its place. -/
scoped syntax (name := substitutedSentence) str &"read" "as" (str,+ <|> &"nothing") : command
/-- Text that the original lacks. -/
scoped syntax (name := addedSentence) "added " str : command

@[command_elab plainSentence] def elabPlainSentence : CommandElab := fun stx => do
  let some text := stx[0].isStrLit? | throwUnsupportedSyntax
  keep stx[0] text .written

@[command_elab substitutedSentence] def elabSubstitutedSentence : CommandElab := fun stx => do
  let some original := stx[0].isStrLit? | throwUnsupportedSyntax
  refuseInStrict stx[0] "`read as`"
  let mut parts : Array Syntax := #[]
  for node in stx[3].topDown do
    if node.isStrLit?.isSome then parts := parts.push node
  if parts.isEmpty then
    cursor.modify fun c => { c with unread := c.unread.push original }
  else
    for part in parts do
      let some text := part.isStrLit? | throwErrorAt part "expected a substitute sentence"
      keep part text (.substitute original)

@[command_elab addedSentence] def elabAddedSentence : CommandElab := fun stx => do
  let some text := stx[1].isStrLit? | throwUnsupportedSyntax
  refuseInStrict stx[1] "`added`"
  keep stx[1] text .added

/-- For checks: `rejects "fragment", … in <command>` succeeds only if the command
fails with an error containing each fragment. Nothing the command declared is kept.
A document that it compiled is not read again. -/
scoped syntax (name := rejectsCmd) "rejects " str,+ " in " command : command
@[command_elab rejectsCmd] def elabRejects : CommandElab := fun stx => do
  let saved ← get
  modify fun st => { st with messages := {} }
  try elabCommand stx[3] catch e => logException e
  let produced := (← get).messages.toList
  set saved
  let mut errors := #[]
  for m in produced do
    if m.severity == .error then errors := errors.push (← m.data.toString)
  for part in stx[1].getSepArgs do
    let some fragment := part.isStrLit? | throwUnsupportedSyntax
    unless errors.any (fun text => text.contains fragment) do
      throwErrorAt part "expected an error containing “{fragment}”, found {errors}"

/-! ## Compiling the document and the closing report -/

private def kindOf (root n : Name) : Option (String × String × String) :=
  match n.replacePrefix root .anonymous with
  | .str (.str (.str .anonymous "party") phrase) "r1" => some ("party", phrase, s!"“{phrase}”")
  | .str (.str .anonymous kind) phrase => some (kind, phrase, s!"“{phrase}”")
  | .str (.str (.str (.str .anonymous "within") scope) kind) phrase => some (kind, phrase, s!"“{phrase}” (within {scope})")
  | _ => none

/-- Compiles every sentence, then reports what no rule uses, what has no owner,
which acts no rule assigns, which limits restrict nothing, and what is undecided. -/
def compileDocument : CommandElabM Unit := do
  let c ← cursor.get
  let sentences ← readLists c.sentences
  let entries ← prescan sentences (← declaredEntries)
  let run : M Unit := do
    for i in [0:sentences.size] do
      if sentences[i]!.skip then continue
      let text := sentences[i]!.text.trimAscii.copy
      modify fun st => { st with toks := (tokenize text).pop, pos := 0, current := i, vars := #[] }
      if let some (found, _) ← matchPhrase ["status"] then
        if found.kind == "status" && ((← eat "when") || (← eat "if") || (← atEnd)) then
          modify fun st => { st with statusHomes := (found.phrase, i) :: st.statusHomes }
    -- Limits are read first, so that each permission is compiled with the limits on it.
    let isLimit := fun (i : Nat) =>
      let toks := (tokenize sentences[i]!.text).toList.map String.toLower
      (toks.zip (toks.drop 1)).any fun (a, b) => a == "only" && (b == "when" || b == "while")
    let all := List.range sentences.size
    for i in all.filter isLimit ++ all.filter (fun i => !isLimit i) do
      let st ← get
      if st.done.contains i || (st.compiled.any (·.1 == i)) || st.failed.contains i || sentences[i]!.skip then continue
      try
        compileSentence i
      catch e =>
        logException e
        modify fun st => { st with failed := i :: st.failed }
      modify fun st => { st with busy := [] }
    let st ← get
    for (src, label) in st.unsettled do
      logWarningAt src m!"unsettled: {label}. The rule cannot establish anything until the text says which: write “every …”."
    for (src, signature) in st.limits do
      unless st.grants.contains signature do
        logErrorAt src "this limits a permission that no sentence grants"
  let _ ← run.run { entries, sentences }
  cursor.set { opened := c.opened }
  let env ← getEnv
  let ns ← getCurrNamespace
  let root := ns ++ vocab
  let rules := ns ++ rulesRoot
  let mine := env.constants.fold (init := #[]) fun acc n _ =>
    if (root.isPrefixOf n || rules.isPrefixOf n) then acc.push n else acc
  let uses := fun (n : Name) => match env.find? n with
    | some info => (match info.value? with | some v => v.getUsedConstants | none => #[])
    | none => #[]
  let reach := fun (start : Array Name) => Id.run do
    let mut seen : NameSet := {}
    let mut frontier := start
    while !frontier.isEmpty do
      let mut next := #[]
      for n in frontier do
        unless seen.contains n do
          seen := seen.insert n
          next := next ++ (uses n).filter (fun m => root.isPrefixOf m)
      frontier := next
    return seen
  let touched := fun (seen : NameSet) (n : Name) =>
    seen.contains n || (seen.toList.any (fun m => n.getPrefix.isPrefixOf m && n.getPrefix != root && (kindOf root n).any (·.1 == "party")))
  let byRules := reach (mine.filter (rules.isPrefixOf ·))
  let byOwners := reach (mine.filter (fun n => (kindOf root n).any (·.1 == "owner")))
  for n in mine do
    let some (kind, phrase, shown) := kindOf root n | continue
    unless ["party", "asset", "act", "term", "figure", "statement", "occasion"].contains kind do continue
    unless touched byRules n do
      if kind == "act" then logWarning m!"unassigned: no rule assigns the act {shown} to anyone"
      else if touched byOwners n then logWarning m!"unused: no rule uses {shown}; only its ownership is stated"
      else logWarning m!"unused: {kind} {shown}"
    if kind == "asset" && !env.contains (root ++ (Name.anonymous.str "owner").str phrase) then
      logError m!"unassigned: {shown} has no owner. Say who owns it, or write `sorry owner \"{phrase}\"`."
  for n in mine do
    let some (kind, _, shown) := kindOf root n | continue
    if (uses n).any (fun m => m == ``HasUndecided.undecided || m == ``Decided.undecided) then
      logInfo m!"undecided: {kind} {shown}"
  unless c.pending.isEmpty do
    logInfo m!"undecided: {c.pending.size} sentences are kept as text and not compiled"
  for original in c.unread do
    logInfo m!"not read: “{original}”"

/-- A document is compiled when its file ends. `compile_document` compiles it earlier, for a file
that goes on to use what the text defines or that holds several documents. -/
scoped elab "compile_document" : command => compileDocument

end Legislation.Proviso
