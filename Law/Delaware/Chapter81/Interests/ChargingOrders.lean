import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-503(a)
(a) A judgment creditor of a member may obtain a charging order against the member interest for
the unsatisfied amount of the judgment. -/
def chargingOrder (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(a)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .judgmentAgainstMember) AND
      fact (.charging c s m creditor .unsatisfiedBalance))
  yields .may forAct ⟨c, .person creditor, .person m, .obtainChargingOrderForUnsatisfiedAmount s⟩

/- § 81-503(b)
(b) The charging order constitutes a lien on a member interest and requires the AIC to pay over
to the holder of the charging order any amount that otherwise would be distributed to the member. -/
def chargedDistributions (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(b)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .creditorHoldsOrder))
  yields .must forAct ⟨c, .person (.company c), .person creditor, .payOtherwiseDistributableAmounts s⟩

/- § 81-503(d)
(d) If distributions will not satisfy the judgment within a reasonable time, the court may order
the sale of the member interest to a person eligible to become a member. On completion, the sale
operates as a transfer under § 81-502 of this title. -/
def judicialSale (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(d)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .creditorHoldsOrder) AND
      fact (.charging c s m creditor .distributionsInsufficientWithinReasonableTime))
  yields .may forAct ⟨c, .hearingCourt c s, .person m, .orderSaleToEligibleBuyer s⟩

/- § 81-503(e)
(e) At any time before a court-ordered sale, the member may extinguish the charging order by
satisfying the judgment and filing a certified notice of satisfaction with the court that issued
the charging order. -/
def extinguishCharge (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(e)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .beforeSale) AND
      fact (.charging c s m creditor .judgmentSatisfied) AND fact (.charging c s m creditor .certifiedSatisfactionFiledWithIssuingCourt))
  yields .may forAct ⟨c, .person m, .person creditor, .extinguishChargingOrder s⟩

/- § 81-503(d)
(d) If distributions will not satisfy the judgment within a reasonable time, the court may order
the sale of the member interest to a person eligible to become a member. On completion, the sale
operates as a transfer under § 81-502 of this title. -/
def completedChargingSale (c : Company) (r : Register c) (m creditor buyer : Person) (s : Suit c) (x : Conveyance c m buyer) : Condition :=
  under "§ 81-503(d)" define "judicial sale operates as a transfer" as
    (judicialSale c r m creditor s).condition AND canServe buyer AND fact (.thirdPartyOrder c m creditor buyer s x .orderIdentifiesThisInterestAndBuyer) AND
    fact (.thirdPartyOrder c m creditor buyer s x .saleCompleted) AND transferRequirements c m buyer x

/- § 81-503(c)
(c) If necessary to collect distributions, the court may: (1) Appoint a receiver with the power
to obtain information relevant to the availability of distributions; and (2) Make all other
orders necessary to give effect to the charging order. -/
def chargingReceiver (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(c)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .creditorHoldsOrder) AND
      fact (.chargingNeed c s creditor .necessaryToCollectDistributions))
  yields .empowered forAct ⟨c, .hearingCourt c s, .person creditor, .appointReceiverAndOrderMeasuresToCollect s⟩

/- § 81-503(f)
(f) This section provides the exclusive remedy for a judgment creditor to enforce a judgment
against a member from the member’s interest. -/
def exclusiveCreditorRemedy (c : Company) (r : Register c) (m creditor : Person) (s : Suit c) : Norm :=
  provision "§ 81-503(f)" when
    actInForce AND (member c r m AND fact (.charging c s m creditor .judgmentAgainstMember))
  yields .countsAs forAct ⟨c, .person creditor, .person m, .chargingOrderExclusiveForCollectionFromInterest s⟩

end Delaware
