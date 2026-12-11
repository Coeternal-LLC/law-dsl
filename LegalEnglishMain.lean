import Lean.Data.Json
import Law.Modules.LegalEnglish.Condition

-- [old Proviso] Command-line reader for the first Proviso surface.

open Lean Legislation.LegalEnglish.Conditions

private def spanJson (s : Span) : Json :=
  Json.mkObj [("start", toJson s.start), ("end", toJson s.stop)]

private def frameJson (f : Frame) : Json :=
  Json.mkObj [("phrase", toJson f.phrase), ("span", spanJson f.span),
    ("negations", toJson (f.negations.map spanJson))]

private def literalJson (l : Literal) : Json :=
  Json.mkObj [("matrix", frameJson l.matrix), ("object", match l.object with
    | none => Json.null
    | some obj => Json.mkObj [("kind", "what"), ("span", spanJson obj.marker),
        ("predicate", frameJson obj.predicate)])]

private def problem (d : Diagnostic) : Json :=
  Json.mkObj [("code", toJson d.code), ("disposition", toJson d.disposition), ("span", spanJson d.span), ("rule", toJson d.rule),
    ("message", toJson d.message), ("suggestions", toJson [d.suggestion])]

private def run (source : String) (phrases : List String) : Except Diagnostic Json := do
  let ast ← parse source
  for literal in ast.literals do
    for f in [literal.matrix] ++ literal.object.toList.map (·.predicate) do
      unless phrases.isEmpty || phrases.contains f.phrase do
        throw ⟨"UNKNOWN_PHRASE", f.span, "vocabulary", s!"unknown reading '{f.phrase}'", "declare the predicate reading"⟩
  return Json.mkObj [("validation", if phrases.isEmpty then "syntax_only" else "predicate_names"),
    ("ast", Json.mkObj [
    ("connective", match ast.joiner with | none => Json.null | some .all => "and" | some .any => "or"),
    ("literals", toJson (ast.literals.map literalJson))]),
    ("tokens", toJson (ast.tokens.map fun t => Json.mkObj [("text", toJson t.text), ("span", spanJson t.toSpan)])),
    ("diagnostics", Json.arr #[])]

/-- Read the condition from standard input. Optional remaining arguments are
the allowed predicate readings; Lean elaboration additionally checks types. -/
def main (args : List String) : IO UInt32 := do
  let "parse-condition" :: "--json" :: vocabulary := args | do
    (← IO.getStderr).putStrLn "usage: legal-english parse-condition --json [allowed-phrase ...] < condition.txt"
    return 2
  let stdin ← IO.getStdin
  let mut bytes := ByteArray.empty
  while bytes.size <= maxBytes do
    let chunk ← stdin.read (min 4096 (maxBytes + 1 - bytes.size)).toUSize
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  let result := if bytes.size > maxBytes then .error (overBudget ⟨0, 0⟩ s!"input exceeds {maxBytes} UTF-8 bytes")
    else match String.fromUTF8? bytes with
      | some source => run source vocabulary
      | none => .error ⟨"BAD_ENCODING", ⟨0, 0⟩, "input", "invalid UTF-8", "supply UTF-8 text"⟩
  match result with
  | .ok result => IO.println result.compress; return 0
  | .error d =>
    IO.println (Json.mkObj [("ast", Json.null), ("diagnostics", toJson [problem d])]).compress
    return 1
