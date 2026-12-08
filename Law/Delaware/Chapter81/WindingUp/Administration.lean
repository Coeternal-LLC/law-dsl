import Law.Delaware.Chapter81.WindingUp.Dissolution
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
def marshalAssets (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Norm :=
  provision "§ 81-602(a),(c)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .must forAct ⟨c, .person (.company c), .public, .marshalAssets⟩

/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
def dischargeDebtsObligationsAndLiabilities (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Norm :=
  provision "§ 81-602(a),(c)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .must forAct ⟨c, .person (.company c), .public, .dischargeDebtsObligationsAndLiabilities⟩

/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
def settleAndCloseActivities (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Norm :=
  provision "§ 81-602(a),(c)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .must forAct ⟨c, .person (.company c), .public, .settleAndCloseActivities⟩

/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
def distributeRemainingAssetsToMember (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Norm :=
  provision "§ 81-602(a),(c)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .must forAct ⟨c, .person (.company c), .public, .distributeRemainingAssetsToMember⟩

/- § 81-606(a)
(a) In winding up, the dissolved AIC must apply the AIC’s assets to discharge the AIC’s
obligations to creditors in order of priority, including any obligations to the member in the
member’s capacity as a creditor. -/
def creditorPriority (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Norm :=
  provision "§ 81-606(a)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .must forAct ⟨c, .person (.company c), .public, .payCreditorsInPriorityIncludingMemberCreditors⟩

/- § 81-606(b)
(b) After complying with subsection (a) of this section, the dissolved AIC may distribute any
remaining assets to the member. -/
def windingUpRemainder (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Condition :=
  under "§ 81-606(b)" define "distribution of assets remaining after creditors" as
    dissolution c r m petitioner s AND fact (.windUp c .dischargedCreditorsInPriority)

/- § 81-607(a)
(a) After the dissolved AIC has finished winding up the AIC’s affairs, the member, legal
representative, or receiver designated to wind up the activities and affairs must file a
certificate of cancellation with the Secretary of State. -/
def cancelAfterWindingUp (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (p : Person) : Norm :=
  provision "§ 81-607(a)" when
    actInForce AND (dissolution c r m petitioner s AND fact (.windUp c .marshalledAssets) AND
      fact (.windUp c .dischargedCreditorsInPriority) AND
      fact (.windUp c .affairsSettledAndClosed) AND
      fact (.windUp c .remainingAssetsDistributed) AND (member c r p OR (withoutMember c r AND
        fact (.windingRole c p s .legalRepresentativeOfLastMember)) OR (fact (.chanceryOrder c s .receiverForCause) AND
        fact (.windingRole c p s .courtDesignatedReceiver))) AND fact (.windingRole c p s .designatedToWindUp))
  yields .must forAct ⟨c, .person p, .secretary, .fileCertificateOfCancellation⟩

/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
def windingLitigation (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (a : Act c) : Norm :=
  provision "§ 81-602(d)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .may forAct ⟨c, .person (.company c), .public, .prosecuteOrDefendCivilCriminalOrAdministrativeActions a⟩

/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
def windingProperty (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (a : Act c) : Norm :=
  provision "§ 81-602(d)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .may forAct ⟨c, .person (.company c), .public, .transferPropertyDuringWindingUp a⟩

/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
def settleDispute (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (a : Act c) : Norm :=
  provision "§ 81-602(d)" when
    actInForce AND (dissolution c r m petitioner s)
  yields .may forAct ⟨c, .person (.company c), .public, .settleDisputesDuringWindingUp a⟩

/- § 81-602(d)(1)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
def operateForLiquidation (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (a : Act c) : Norm :=
  provision "§ 81-602(d)(1)" when
    actInForce AND (dissolution c r m petitioner s AND fact (.windingActivity c a .reasonablyNecessaryOperatingTimeToMaximizeAssets))
  yields .may forAct ⟨c, .person (.company c), .public, .operateTemporarilyToMaximizeAssets a⟩

end Delaware
