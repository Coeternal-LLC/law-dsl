import Law.Core.Analysis

namespace Legislation
/- § 81-104 “unless the contract provides otherwise”; § 81-205(b) “If the operating
   agreement does not address a matter, this chapter governs the matter.”
   Select the applicable law before comparing priorities. Field and conflict
   preemption affect validity, and the outcome retains the invalidated provisions. -/
inductive Binding | mandatory | defaultRule deriving Repr, DecidableEq
structure Ranked (Q : Type) [Signature Q] extends Candidate Q where
  source : String
  field : String
  choice : Formula Q
  binding : Binding
  specificity : Nat
  published : Moment
  appliesFrom : Moment
  inForce : Formula Q
  retroactivityAuthorized : Formula Q

inductive Reach | field (name : String) | provisionId (id : String) deriving Repr
structure Preemption (Q : Type) [Signature Q] where
  source : String
  reach : Reach
  condition : Formula Q

/- § 81-205(a),(d) “Except as provided in subsections (c) and (d) ... the operating
   agreement governs”. The higher source names the lower departure and its condition. -/
structure Departure (Q : Type) [Signature Q] where
  higherRule : String
  lowerRule : String
  condition : Formula Q

structure Ruling where
  decision : Decision
  invalidated : List String
  deriving Repr
private def reaches (target : Reach) (field id : String) : Bool :=
  match target with | .field f => f == field | .provisionId k => k == id

/- § 81-101(b) “This chapter is subject in all respects to the Regulatory Sandbox Act.”
   The order of comparison is source rank, specificity within one source, and
   publication time within that source. Incomparable sources remain incomparable. -/
def resolveRanked {Q O} [Signature Q] (book : RecordBook Q O) (v : View O)
    (rules : List (Ranked Q)) (hierarchy : List Priority) (preemptions : List (Preemption Q))
    (departures : List (Departure Q)) : Ruling := Id.run do
  let sources := (hierarchy.flatMap (fun edge => [edge.higher, edge.lower])).eraseDups
  if sources.any (fun s => outranks hierarchy s s) then
    return ⟨.invalidDraft "cyclic source hierarchy", []⟩
  let mut candidates := []
  let mut invalid := []
  for rule in rules do
    let applicable := rule.choice AND rule.inForce AND
      .literal (decide (rule.appliesFrom.minute ≤ v.valid.minute)) AND
      (.literal (decide (rule.published.minute ≤ rule.appliesFrom.minute)) OR rule.retroactivityAuthorized)
    let attacks := preemptions.filter fun higher =>
      outranks hierarchy higher.source rule.source && reaches higher.reach rule.field rule.citation
    let preempted := Term.any (attacks.map (·.condition))
    if (applicable AND preempted).eval book v == some true then invalid := rule.citation :: invalid
    candidates := {rule.toCandidate with guard := applicable AND NOT preempted AND rule.guard} :: candidates
  let mut order := []
  for high in rules do
    for low in rules do
      if outranks hierarchy high.source low.source then
        let allowed := Term.any ((departures.filter fun d =>
          d.higherRule == high.citation && d.lowerRule == low.citation).map (·.condition))
        if high.binding == .defaultRule then
          match allowed.eval book v with
          | some true => order := ⟨low.citation, high.citation⟩ :: order
          | some false => order := ⟨high.citation, low.citation⟩ :: order
          | none =>
            let relevant := fun (id : String) => candidates.any (fun candidate =>
              candidate.citation == id && candidate.guard.eval book v != some false)
            if high.stance != low.stance && relevant high.citation && relevant low.citation then
              return ⟨.unresolved, invalid.reverse⟩
        else order := ⟨high.citation, low.citation⟩ :: order
      else if high.source == low.source && (high.specificity > low.specificity ||
          (high.specificity == low.specificity && high.published.minute > low.published.minute)) then
        order := ⟨high.citation, low.citation⟩ :: order
  return ⟨resolve book v candidates order, invalid.reverse⟩
end Legislation
