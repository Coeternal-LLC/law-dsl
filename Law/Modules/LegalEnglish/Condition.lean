import Std

-- [old Proviso] Condition grammar of the first Proviso surface (Law.Modules.LegalEnglish).

/-! The Boolean grammar consumes the entire condition. Domain predicates remain
typed vocabulary entries in the elaborator. Offsets count Unicode scalar values
and are half-open, relative to the beginning of the supplied condition. -/
namespace Legislation.LegalEnglish.Conditions

structure Span where
  start : Nat
  stop : Nat
  deriving Repr, BEq, Inhabited

structure Token extends Span where
  text : String
  deriving Repr, BEq, Inhabited

structure Diagnostic where
  code : String
  span : Span
  rule : String
  message : String
  suggestion : String
  deriving Repr, BEq, Inhabited

inductive Join | all | any deriving Repr, BEq, Inhabited

structure Frame where
  phrase : String
  span : Span
  negations : Array Span
  deriving Repr, BEq, Inhabited

structure RelativeObject where
  marker : Span
  predicate : Frame
  deriving Repr, BEq, Inhabited

structure Literal where
  matrix : Frame
  object : Option RelativeObject
  deriving Repr, BEq, Inhabited

structure Condition where
  literals : Array Literal
  joiner : Option Join
  /-- Includes spaces and punctuation, so concatenating token texts is lossless. -/
  tokens : Array Token
  deriving Repr, BEq, Inhabited

private def isWord (c : Char) := c.isAlphanum || c == '-' || c == '\''

def tokenize (s : String) : Array Token := Id.run do
  let mut result := #[]
  let mut pos := 0
  let mut chars := s.toList
  while let c :: rest := chars do
    let (body, tail) := if isWord c then rest.span isWord
      else if c.isWhitespace then rest.span Char.isWhitespace else ([], rest)
    let word := String.ofList (c :: body)
    let stop := pos + body.length + 1
    result := result.push ⟨⟨pos, stop⟩, word⟩
    pos := stop
    chars := tail
  return result

private def diagnostic (code : String) (span : Span) (msg hint : String) : Diagnostic :=
  ⟨code, span, "condition", msg, hint⟩

/-- Per-input limits also bound macro expansion of a condition. -/
def maxBytes := 16384
def maxTokens := 2048
def maxOperands := 128
def maxNegations := 16

def Diagnostic.disposition (d : Diagnostic) : String :=
  if d.code == "RESOURCE_LIMIT" then "limit_reached"
  else if ["CLAUSE_SCOPE", "MIXED_CONNECTIVE", "AND_OR", "PRIORITY", "PROVISO"].contains d.code then "needs_review"
  else "revise_input"

def overBudget (span : Span) (message : String) : Diagnostic :=
  ⟨"RESOURCE_LIMIT", span, "budget", message, "split the provision at a genuine clause boundary"⟩

/-- Gate every drafting form before rewriting or elaborating its text. Match
complete tokens so, e.g., "provided services" remains ordinary vocabulary. -/
def checkedTokens (source : String) : Except Diagnostic (Array Token) := do
  if source.utf8ByteSize > maxBytes then throw (overBudget ⟨0, 0⟩ s!"input exceeds {maxBytes} UTF-8 bytes")
  let tokens := tokenize source
  let significant := tokens.filter (fun t => !t.text.toList.all Char.isWhitespace)
  if significant.size > maxTokens then throw (overBudget significant[maxTokens]!.toSpan s!"input exceeds {maxTokens} tokens")
  let patterns := [
    (#["and", "/", "or"], "AND_OR", "choose an explicit connective"),
    (#["notwithstanding"], "PRIORITY", "identify the overriding rule and its scope"),
    (#["subject", "to"], "PRIORITY", "identify the controlling provision"),
    (#["except", "as", "provided", "in"], "PRIORITY", "identify the exception and its target"),
    (#["provided", "that"], "PROVISO", "identify what the proviso qualifies"),
    (#["provided", ",", "however", ","], "PROVISO", "identify what the proviso qualifies")]
  for i in [:significant.size] do
    for (pattern, code, hint) in patterns do
      if significant[i]!.text.toLower == pattern[0]! &&
          (significant.extract i (i + pattern.size)).map (·.text.toLower) == pattern then
        throw ⟨code, ⟨significant[i]!.start, significant[i + pattern.size - 1]!.stop⟩,
          "preflight", "construction requires an explicit interpretation", hint⟩
  return tokens

private def frame (tokens : Array Token) (endSpan : Span) : Except Diagnostic Frame := do
  let some first := tokens[0]? | throw (diagnostic "EMPTY_LITERAL" endSpan "expected a predicate" "supply a declared predicate")
  let mut start := 0
  let mut negations := #[]
  while (tokens.extract start (start + 4)).map (·.text) == #["it", "is", "false", "that"] do
    if negations.size >= maxNegations then throw (overBudget tokens[start]!.toSpan "too many nested negations")
    negations := negations.push ⟨tokens[start]!.start, tokens[start+3]!.stop⟩
    start := start + 4
  let mut verbNegated := false
  let mut normalized := #[]
  for i in [start:tokens.size] do
    let t := tokens[i]!
    if t.text == "not" then
      unless i > start && tokens[i-1]!.text == "has" && i + 1 < tokens.size do
        throw (diagnostic "NEG_PLACEMENT" t.toSpan "expected 'has not' followed by a predicate" "use an explicit clause")
      if verbNegated then throw (diagnostic "CLAUSE_SCOPE" t.toSpan "two verb negatives without a clause boundary" "make the subordinate clause explicit")
      if negations.size >= maxNegations then throw (overBudget t.toSpan "too many nested negations")
      negations := negations.push t.toSpan
      verbNegated := true
    else
      if ["if", "when", "unless", "only", "may", "shall", "must", "can", "means", "cannot",
          "includes", "comprise"].contains t.text.toLower then
        throw (diagnostic "RESERVED_IN_PHRASE" t.toSpan "grammar word in predicate" "separate the condition from the operative sentence")
      normalized := normalized.push t.text
  if normalized.isEmpty then throw (diagnostic "EMPTY_LITERAL" endSpan "negation needs an operand" "supply a predicate")
  return ⟨String.intercalate " " normalized.toList, ⟨first.start, tokens.back!.stop⟩, negations⟩

private def literal (words : Array Token) (endSpan : Span) : Except Diagnostic Literal := do
  let some i := words.findIdx? (fun t => t.text == "what") |
    return ⟨← frame words endSpan, none⟩
  let marker := words[i]!.toSpan
  let rest := words.extract (i+1) words.size
  if let some nested := rest.find? (fun t => t.text == "what") then
    throw (diagnostic "CLAUSE_SCOPE" nested.toSpan "nested object extraction needs a declared reading" "name the inner description")
  return ⟨← frame (words.extract 0 i) marker, some ⟨marker, ← frame rest endSpan⟩⟩

def parse (source : String) : Except Diagnostic Condition := do
  let tokens ← checkedTokens source
  let eof := Span.mk source.length source.length
  let mut terms := #[]
  let mut words := #[]
  let mut joiner := none
  let mut comma := false
  let mut serial := false
  for t in tokens do
    if t.text.toList.all Char.isWhitespace then continue
    if terms.size >= maxOperands then throw (overBudget t.toSpan "too many condition operands")
    if [",", "and", "or"].contains t.text && words.any (fun w => w.text == "what") then
      throw (diagnostic "CLAUSE_SCOPE" t.toSpan "coordination after a relative has two possible attachment sites" "name the relative or the entire condition")
    if t.text == "," then
      if joiner.isSome then throw (diagnostic "BAD_LIST" t.toSpan "comma after final connective" "put the connective before the last item")
      terms := terms.push (← literal words t.toSpan)
      words := #[]
      comma := true
      serial := true
    else if t.text == "and" || t.text == "or" then
      let op := if t.text == "and" then Join.all else Join.any
      if let some prior := joiner then
        if prior != op then throw (diagnostic "MIXED_CONNECTIVE" t.toSpan "mixed and/or coordination" "name the grouped subcondition")
        if serial then throw (diagnostic "BAD_LIST" t.toSpan "more than one final connective" "use one final connective")
      unless comma do terms := terms.push (← literal words t.toSpan)
      words := #[]
      joiner := some op
      comma := false
    else
      unless t.text.toList.all isWord do
        throw (diagnostic "BAD_CHAR" t.toSpan "unexpected character in predicate" "use a declared phrase")
      words := words.push t
      comma := false
  terms := terms.push (← literal words eof)
  if serial && joiner.isNone then throw (diagnostic "BAD_LIST" eof "missing final connective" "end the list with 'and' or 'or'")
  return ⟨terms, joiner, tokens⟩

end Legislation.LegalEnglish.Conditions
