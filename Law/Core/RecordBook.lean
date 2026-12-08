import Law.Core.Language

namespace Legislation
/- § 81-103(a) “A person knows a fact if the person ... Has actual knowledge of the fact”.
   An entry can be public or visible to one observer. The receipt identifies a single
   primitive question. Insertions keep that question and its statutory issuer together. -/
structure Entry (Q O : Type) [s : Signature Q] where
  observer : Option O
  question : Q
  receipt : Receipt (s.authority question) question

/- § 81-116(d) “as to persons relying on the uncorrected filing”.
   Resolve evidence in the observer's view and at both requested dates.
   A later-recorded correction can change a historical query. Equal-time
   contradictory observations yield an unresolved question. -/
def Entry.forQuery {Q O} [s : Signature Q] [DecidableEq Q] [DecidableEq O]
    (v : View O) (q : Q) (entry : Entry Q O) : Option (Receipt (s.authority q) q) := do
  guard (entry.observer.all (fun p => decide (p = v.observer)))
  if h : entry.question = q then
    let r : Receipt (s.authority q) q := h ▸ entry.receipt
    guard (r.recorded.minute ≤ v.known.minute && r.fromTime.minute ≤ v.valid.minute &&
      r.untilTime.all (fun t => v.valid.minute < t.minute))
    return r
  else none

def records {Q O} [s : Signature Q] [DecidableEq Q] [DecidableEq O]
    (entries : List (Entry Q O)) : RecordBook Q O where
  lookup v q := do
    let matching := entries.filterMap (Entry.forQuery v q)
    let latest ← (matching.map (·.recorded.minute)).max?
    let candidates := matching.filter (fun r => r.recorded.minute == latest)
    let first ← candidates.head?
    guard (candidates.all (fun other => Term.same (s.sort q) first.value other.value))
    return first

/- § 81-102(19) “determined by the Secretary of State”.
   Only the application boundary constructs receipts. No API accepts a receipt for
   a named statutory definition. A receipt for a different issuer fails to type-check. -/
def attest {Q O} [s : Signature Q] (observer : Option O) (q : Q)
    (receipt : Receipt (s.authority q) q) : Entry Q O := ⟨observer, q, receipt⟩
end Legislation
