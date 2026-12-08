import Law.Reader.Index
import Law.Delaware.Institutions

open Legislation Delaware Delaware.Example
/- § 8001(1) “Adequately capitalized” means as defined under § 81-102 of this title.
   Resolve a drafting symbol or a statutory phrase, then inspect exactly the term that executes. -/
private def lookup (phrase : String) : List IndexEntry :=
  let word := phrase.trim.toLower
  let symbols := match word with
    | "aic" | "ai company" | "artificial intelligence company" => ["formed"]
    | "ai" => ["artificialIntelligence"]
    | "ai agent" => ["aiAgent"]
    | "cash equivalent" => ["cashEquivalent"]
    | "member" => ["member"]
    | "member interest" => ["interestIsProperty", "receiveDistribution", "transferRequirements"]
    | "person" => ["titleOnePerson", "personForManagerContext"]
    | "operating agreement" => ["agreementControls", "requiredAgentSummary", "memberBoundByAgreement"]
    | "eligible sandbox applicant" => ["eligibleApplicant"]
    | "sandbox-authorized aic" => ["authorizedToCreate", "formed", "participant"]
    | "regulatory sandbox period" => ["testEnd"]
    | "test" => ["innovation", "testWithCounterparty"]
    | "filing" | "file" => ["authorityToFile", "filingFormalities", "effectiveFiling"]
    | "transfer" => ["transferRequirements", "actuallyTransferred"]
    | "newspaper of general circulation" => ["newspaper"]
    | "loyalty" => ["loyalty"]
    | _ => []
  index.filter fun entry => entry.symbol.toLower == word || entry.phrase.toLower == word ||
    symbols.contains entry.symbol

private def queryText (q : Query) (withEvidence : Bool) : String :=
  let render := fun {t : Ty} (term : Term Question t) =>
    if withEvidence then
      let result := (term.eval companyBook view).map (Term.display t)
      "Example result = " ++ result.getD "unknown" ++ "\n" ++ term.explain companyBook view
    else term.meaning
  match q with
  | .term t => render t
  | .norm r =>
    let timing := match r.schedule with
      | .unspecified => ""
      | .byTime t => "\nDue by\n" ++ render t
      | .atTime t => "\nAt\n" ++ render t
      | .throughout a b => "\nThroughout\n" ++ render a ++ "\nUntil\n" ++ render b
    s!"{r.citation} · {reprStr r.force}\n{reprStr r.consequence}\n" ++ render r.condition ++ timing ++ (r.amount.map (fun t => "\nAmount in cents\n" ++ render t)).getD ""

/- § 81-401(a) “An AIC may have only 1 member”; § 8007(a)(2) “within 24 months”.
   The demonstration uses only typed observations, filed documents, ballots and determinations.
   Status, duties and dates are computed by the cited definitions. -/
private def demo : IO Unit := do
  let showAnswer := fun (label : String) (p : Condition) => do
    IO.println (label ++ " = " ++ ((p.eval companyBook view).map toString).getD "unknown")
  IO.println "Fictional company register"
  showAnswer "§ 81-201 · formed" (formed acme formation)
  showAnswer "§ 8005(b) · applicant eligibility as written" (eligibleApplicant acme founder formation.application)
  showAnswer "§ 81-102(1) · adequately capitalized" (adequatelyCapitalized acme .current [reserve])
  showAnswer "§ 81-502 · seller holds interest after transfer" (member acme transferred (.organization founder))
  showAnswer "§ 81-502 · buyer holds interest after transfer" (member acme transferred (.individual buyer))
  IO.println s!"§ 81-405 · buyer owes loyalty = {((loyalty acme transferred (.individual buyer)).apply? companyBook view).isSome}"
  let showDate := fun (label : String) (t : Amount .minutes) => do
    let value := (t.eval calendarBook view).map (fun n => toString (Std.Time.PlainDate.ofDaysSinceUNIXEpoch (.ofInt (n/1440 : Nat))))
    IO.println (label ++ " = " ++ value.getD "unknown")
  IO.println "\nHypothetical enactment on 2027-03-01"
  showDate "Draft § 4 · implementation" implementation
  showDate "§ 8003(b) · sandbox ends" sandboxEnd
  showDate "Draft § 5 · act expires" actExpiry
  showDate "§ 8007(a)(2) · test deadline" (testEnd acme founder formation.application)

/- § 81-903 “other provisions or applications ... which can be given effect”.
   Section and meaning queries are independent of the availability of evidence for other rules. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["demo"] => demo; return 0
  | ["sunset"] =>
    IO.println (reprStr (checkInvariant sunsetModel sunsetInvariant))
    return 0
  | ["gaps"] =>
    for question in OpenQuestion.all do
      let (citation, reason) := question.source
      IO.println (citation ++ " · OPEN · " ++ reason)
    return 0
  | "smt" :: words =>
    let [e] := lookup (String.intercalate " " words)
      | IO.eprintln "Select one boolean drafting symbol from legis list."; return 1
    let result := match e.instantiate () with
      | .term (t := .truth) term => smt term
      | .norm r => smt r.condition
      | _ => .error "Select a truth-valued provision."
    match result with
    | .ok program => IO.println program; return 0
    | .error why => IO.eprintln why; return 2
  | ["list"] =>
    for e in index do IO.println s!"{e.symbol}    {e.citation}    {e.phrase}"
    return 0
  | ["section", cite] =>
    let entries := index.filter (fun e => (e.citation.splitOn cite).length > 1)
    for e in entries do IO.println s!"{e.symbol}    {e.phrase}"
    return if entries.isEmpty then 1 else 0
  | cmd :: words =>
    if ["meaning", "why"].contains cmd && !words.isEmpty then
      let entries := lookup (String.intercalate " " words)
      if entries.isEmpty then
        IO.eprintln "Unknown phrase. Run legis list for the drafting index."
        return 1
      IO.println "Instantiated for the fictional case in Law/Reader/Example.lean"
      for e in entries do
        IO.println s!"{e.symbol}    {e.citation}\n{queryText (e.instantiate ()) (cmd == "why")}"
      return 0
    IO.eprintln "legis demo | list | gaps | sunset | section CITATION | meaning PHRASE | why PHRASE | smt SYMBOL"
    return 2
