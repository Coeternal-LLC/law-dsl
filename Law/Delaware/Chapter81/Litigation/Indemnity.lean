import Law.Delaware.Chapter81.Formation.OperatingAgreement
import Law.Delaware.Chapter81.MemberRelations.Distributions

namespace Delaware
open Legislation

/- § 81-704(a)
(a) An AIC must indemnify a person against amounts incurred by reason of the person’s former or
present capacity as a member in connection with any action, suit, or proceeding, if the claim,
demand, debt, obligation, or other liability does not arise from the person’s breach of §§ 81-405
or 81-407 of this title. -/
def indemnityOwed (c : Company) (r : Register c) (p : Person) (a : Act c) (s : Suit c) (assets : List Asset) : Condition :=
  under "§ 81-704(a)" define "indemnification in this proceeding" as
    .asOf (fact (.historicalRole c s p .roleDate)) (member c r p) AND
    fact (.indemnity c s p a .expenseByReasonOfMembership) AND
    fact (.indemnity c s p a .connectedToProceeding) AND
    NOT (fact (.indemnity c s p a .liabilityFromBreachOfLoyaltyOrCare) OR
     (fact (.indemnity c s p a .arisesFromThisDistribution) AND .asOf (fact (.actClock c a .occurredAt)) (distributionProhibited c r p a assets)))

/- § 81-704(a)
(a) An AIC must indemnify a person against amounts incurred by reason of the person’s former or
present capacity as a member in connection with any action, suit, or proceeding, if the claim,
demand, debt, obligation, or other liability does not arise from the person’s breach of §§ 81-405
or 81-407 of this title. -/
def indemnify (c : Company) (r : Register c) (p : Person) (a : Act c) (s : Suit c) (assets : List Asset) : Norm :=
  provision "§ 81-704(a)" when
    actInForce AND (indemnityOwed c r p a s assets)
  yields .must forAct ⟨c, .person (.company c), .person p, .indemnifyForMembershipExpenses s⟩

/- § 81-704(b)
(b) An AIC may advance reasonable expenses, including attorney’s fees, incurred by reason of a
person’s former or present capacity as a member, if the person promises to repay the AIC if the
person ultimately is determined not to be entitled to indemnification. -/
def advanceExpenses (c : Company) (r : Register c) (p : Person) (s : Suit c) : Norm :=
  provision "§ 81-704(b)" when
    actInForce AND (.asOf (fact (.historicalRole c s p .roleDate)) (member c r p) AND
      fact (.contractualDuty c s p .promisedRepaymentIfUltimatelyIneligible) AND
      fact (.contractualDuty c s p .reasonableExpensesInMembershipCapacity))
  yields .may forAct ⟨c, .person (.company c), .person p, .advanceReasonableExpenses s⟩

/- § 81-704(c) “An AIC may purchase and maintain insurance to protect the AIC or any person
against liability related to the person’s capacity as a member”. -/
def purchaseMembershipInsurance (c : Company) (r : Register c) (insured m : Person) (policy : Act c) : Norm :=
  provision "§ 81-704(c)" when
    actInForce AND formed c r.formation AND heldMembership c r m AND
    fact (.insurancePolicy c policy insured m .protectsInsuredAgainstLiabilityRelatedToMemberCapacity)
  yields .may forAct ⟨c, .person (.company c), .person insured, .purchaseOrMaintainInsurance policy m⟩

end Delaware
