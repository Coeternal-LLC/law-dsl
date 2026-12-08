import Law.Core.Sources
import Law.Delaware.Chapter81.MemberRelations.Conduct
import Law.Delaware.Chapter81.MemberRelations.Distributions

namespace Delaware
open Legislation

/- § 8002(d) “must provide the designation in writing to the Chair. An individual
   attending a meeting on behalf of a member serving by virtue of position has the
   same duties and rights as the member serving by virtue of position.”
   Scope is one identified meeting and purpose. Only the four ex-officio seats can
   issue this delegation. The delegate has zero further delegation depth. -/
inductive MeetingPurpose | representSeat deriving DecidableEq, Repr
abbrev MeetingGrant := Grant Human Meeting MeetingPurpose
def seatGrant (person : Human) (meeting : Meeting) (from_ until_ : Moment) (depth : Nat) : MeetingGrant :=
  ⟨person, [meeting], [.representSeat], from_, until_, depth⟩

def seatRoot (b : Book) (v : Perspective) (seat : ExOfficio) (meeting : Meeting)
    (from_ until_ : Moment) (g : MeetingGrant) : Prop :=
  g = seatGrant g.holder meeting from_ until_ 1 ∧
    Established b v (fact (.officeHolder seat g.holder .holdsOffice))

def designation (seat : ExOfficio) (holder designee : Human) (meeting : Meeting) : Condition :=
  under "§ 8002(d)" define "written designation to attend this meeting" as
    fact (.officeHolder seat holder .holdsOffice) AND
    fact (.writtenDesignation seat holder designee meeting .deliveredInWritingToChair) AND
    fact (.writtenDesignation seat holder designee meeting .namedToAttendInPlaceOfHolder)

def delegateSeat {b : Book} {v : Perspective} {seat holder designee meeting}
    (from_ until_ : Moment) (serial : Nat)
    (incumbent : Established b v (fact (.officeHolder seat holder .holdsOffice)))
    (written : Established b v (designation seat holder designee meeting)) :
    { _p : Power (seatRoot b v seat meeting from_ until_) (fun _ _ => False)
      (fun g d _ => Established b v (designation seat g.holder d.holder meeting))
      (seatGrant designee meeting from_ until_ 0) // Established b v (designation seat holder designee meeting) } := by
  have root : seatRoot b v seat meeting from_ until_ (seatGrant holder meeting from_ until_ 1) := ⟨rfl, incumbent⟩
  exact ⟨.delegate (.rootGrant root) ⟨holder, serial⟩ rfl written
    ⟨fun _ h => h, fun _ h => h, Nat.le_refl _, Nat.le_refl _⟩ (show 0 < 1 by decide), written⟩

/- § 81-404 “The member must document any action the member takes in a signed record.”
   Discharge requires a signed record of that very person's act in that company.
   A history can be closed only when all registered duties have left the open list. -/
structure DocumentationDuty (c : Company) where
  member : Person
  act : Act c
  deriving Repr, DecidableEq

def documentationCreated {c} (r : Register c) (b : Book) (v : Perspective) (d : DocumentationDuty c) : Prop :=
  Established b v (documentMemberAct c r d.member d.act).condition

def documentationSettled {c} (b : Book) (v : Perspective) (d : DocumentationDuty c) : Resolution → Prop
  | .discharged => ∃ record, Established b v (documentedAction c d.act d.member record)
  | .waived | .released => False

/- § 81-407(a) “Notwithstanding § 81-406 of this title”.
   Both dispositions concern one distribution by one AIC to the named member. -/
def distributionDecision (c : Company) (r : Register c) (m : Person) (a : Act c)
    (assets : List Asset) (b : Book) (v : Perspective) : Decision :=
  resolve b v [
    ⟨"§ 81-406(a)", .allow, .defeasible,
      actInForce AND member c r m AND fact (.distributionEvidence c a m .beforeDissolution)⟩,
    ⟨"§ 81-407(a)", .forbid, .strict, actInForce AND distributionProhibited c r m a assets⟩]
    [⟨"§ 81-407(a)", "§ 81-406(a)"⟩]
end Delaware
