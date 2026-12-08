import Law.Core.Language

namespace Legislation
/-- The same proposition can be uttered by different parties, in different
capacities, on distinct occasions. Assertion is data, never a proof of content. -/
structure Assertion (Party Capacity Occasion Content : Type) where
  speaker : Party
  capacity : Capacity
  occasion : Occasion
  content : Content
  deriving Repr, DecidableEq

/-- A vocabulary supplies a typed primitive for the occurrence of the utterance. -/
class Reports (Q Party Capacity Occasion Content : Type) [sig : Signature Q] where
  issuer : Party → sig.Authority
  occurred : (s : Assertion Party Capacity Occasion Content) →
    { q : Q // sig.sort q = .truth ∧ sig.authority q = issuer s.speaker }

def says {Q P C O A} [Signature Q] [Reports Q P C O A]
    (statement : Assertion P C O A) : Formula Q :=
  let q := Reports.occurred (Q := Q) statement
  cast (congrArg (Term Q) q.property.1) (Term.read q.val)

/-- The instrument and the conduct are assessed on the review record. What
the counterparty could verify is fixed at the time of the transaction. -/
structure RelianceRule (Q T Observer Effect : Type) [Signature Q] where
  citation : String
  applicable : T → Formula Q
  presented : T → Formula Q
  acted : T → Formula Q
  counterparty : T → Observer
  time : T → Moment
  effect : T → Effect

def RelianceRule.assess {Q T O E} [Signature Q] (r : RelianceRule Q T O E)
    (book : RecordBook Q O) (reviewer : O) (cutoff : Moment) (t : T) : Option Bool := do
  let time := r.time t
  guard (time.minute ≤ cutoff.minute)
  let review := ⟨reviewer, time, cutoff⟩
  let thenView := ⟨r.counterparty t, time, time⟩
  Term.and3 ((r.applicable t).eval book review)
    (Term.and3 ((r.presented t).eval book thenView) ((r.acted t).eval book review))

def RelianceRule.apply? {Q T O E} [Signature Q] (r : RelianceRule Q T O E)
    (book : RecordBook Q O) (reviewer : O) (cutoff : Moment) (t : T) :
    Option { e : E // e = r.effect t ∧ r.assess book reviewer cutoff t = some true } :=
  if h : r.assess book reviewer cutoff t = some true then some ⟨_, rfl, h⟩ else none
end Legislation
