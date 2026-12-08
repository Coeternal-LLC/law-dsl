import Law.Authorities.Federal.Bankruptcy
import Law.Delaware.Chapter81.Formation.Certificate
import Law.Delaware.Chapter81.Interests.TransferRequirements

namespace Delaware
open Legislation

/- § 81-102(8)
(8) “Debtor in bankruptcy” means a person that is the subject of: a. An order for relief under
Title 11 of the United States Code or a comparable order under a successor statute of general
application; or b. A comparable order under federal, state, or foreign law governing insolvency. -/
def debtorInBankruptcy (p : Person) : Condition :=
  under "§ 81-102(8)" define "debtor in bankruptcy" as
    voluntaryOrderForRelief p OR fact (.bankruptcyOrder p .titleElevenOrder) OR
    fact (.bankruptcyOrder p .successorGeneralOrder) OR
    fact (.bankruptcyOrder p .comparableInsolvencyOrder)

/- § 81-401(c)
(c) A person automatically ceases to be a member if: (1) In the case of an individual: a. The
individual dies; b. A guardian or conservator is appointed for the individual; or c. A court
determines that the individual cannot perform the duties of a member; (2) In the case of an
entity: a. The entity is dissolved; or b. The entity ceases to meet the criteria for serving as a
member; (3) The person becomes a debtor in bankruptcy; (4) The person signs an assignment for the
benefit of creditors; or (5) The person seeks, consents to, or acquiesces in the appointment of a
trustee or receiver. -/
def cessationGround (c : Company) (p : Person) : Condition :=
  under "§ 81-401(c)" define "automatic cessation of membership" as
    debtorInBankruptcy p OR fact (.cessationAct p .signedAssignmentForBenefitOfCreditors) OR
    fact (.cessationAct p .soughtConsentedOrAcquiescedToTrusteeOrReceiver) OR
    (match p with
     | .individual h => fact (.humanCessation h .deceased) OR fact (.humanCessation h .guardianOrConservatorAppointed) OR
       fact (.courtIncapacity c h .courtDeterminedCannotPerform)
     | .organization o => fact (.entityCessation o .dissolved) OR NOT (canServe p)
     | _ => .literal false)

/- § 81-401(a),(b); § 81-502(b)
(a) An AIC may have only 1 member.
(b) A person becomes a member: (1) On filing of the certificate of formation identifying the
person as the initial member; or (2) As provided in §§ 81-502 or 81-503(d) of this title.
(b) A transfer of a member interest cannot become effective before the effectiveness of the
filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of this
section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. -/
/-- Replaying a change constructs new membership formulas from the preceding ones.
The seller must hold the interest at that event. A void transfer preserves the old holder. -/
def applyChange {c : Company} (prior : Person → Condition) (event : Change c) (p : Person) : Condition :=
  match event with
  | .transfer time seller buyer instrument =>
      let valid := Term.atTime time (prior seller AND transferRequirements c seller buyer instrument)
      .ifElse (atLeast .clock (number time.minute) AND valid) (.literal (decide (p = buyer))) (prior p)
  | .cessation time holder =>
      let ceased := Term.atTime time (prior holder AND cessationGround c holder)
      prior p AND NOT (.literal (p == holder) AND atLeast .clock (number time.minute) AND ceased)

def replay {c : Company} (r : Register c) : Person → Condition :=
  r.changes.foldl applyChange (fun p =>
    .literal (decide (p = .organization r.formation.founder)) AND formed c r.formation)

/- § 81-116(d); § 81-502
(d) A certificate of correction is effective as of the effective time of the filing that it
corrects or nullifies except for purposes of § 81-103(d) of this title and as to persons relying
on the uncorrected filing and adversely affected by the correction or nullification. For those
purposes and as to those persons, the certificate of correction is effective when filed.
§ 81-502. Transfer of member interest. (a) A member may not transfer a member interest unless:
(1) The member transfers 100% of a member interest to a person that can serve as a member; (2)
The operating agreement is amended or restated to provide for the admission of the transferee as
a member; and (3) The certificate of formation is amended to state the name of the transferee
member. (b) A transfer of a member interest cannot become effective before the effectiveness of
the filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of
this section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. (c) On becoming the member, the transferee becomes liable for all
obligations of the transferor. (d) Any non-compliant transfer is void. -/
def settledRegister (c : Company) (r : Register c) : Condition :=
  let instruments := r.formation.certificate :: r.changes.filterMap (fun
    | .transfer _ _ _ x => some x.instrument
    | .cessation .. => none)
  together (r.corrections.map fun (original, correction) =>
    .ifElse (.literal (instruments.contains original) AND
        .atRecordTime (fact (.filingFeatures c correction .physicallyFiled)))
      (OpenQuestion.term .correctedTitle)
      (.literal true))

/- § 81-401(b) “On filing of the certificate of formation ... or ... §§ 81-502
or 81-503(d)”. A closed history covers the initial instrument, later changes of
title, and relevant corrections known to this observer. -/
def completeRegister (c : Company) (r : Register c) : Condition :=
  under "§§ 81-401, 81-502, 81-116(d)" define "complete ordered register of title" as
    settledRegister c r AND
    fact (.registerEvidence c r .completeChronologyOfInstrumentsAndCessationEvents) AND
    .literal (decide ((r.changes.map (fun e => e.time.minute)).Pairwise (· ≤ ·)))

/- § 81-401(a),(b); § 81-502(b)
(a) An AIC may have only 1 member.
(b) A person becomes a member: (1) On filing of the certificate of formation identifying the
person as the initial member; or (2) As provided in §§ 81-502 or 81-503(d) of this title.
(b) A transfer of a member interest cannot become effective before the effectiveness of the
filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of this
section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. -/
def member (c : Company) (r : Register c) (p : Person) : Condition :=
  under "§§ 81-102(16), 81-201(e), 81-401, 81-502" define "sole member" as
    .provided (completeRegister c r) (replay r p)

end Delaware
