import Law.Delaware.Chapter81.General.Capitalization
import Law.Delaware.Chapter81.Management.Manager

namespace Delaware
open Legislation

/- § 81-102(9)
(9) “Distribution” means a transfer of property from an AIC to the member. -/
def distribution (c : Company) (r : Register c) (m : Person) (a : Act c) : Condition :=
  under "§ 81-102(9)" define "distribution" as
    member c r m AND fact (.distributionEvidence c a m .fromCompany) AND
    fact (.distributionEvidence c a m .propertyTransferredToMember)

/- § 81-407(a)
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
def distributionProhibited (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Condition :=
  under "§ 81-407(a)" define "distribution prohibited before dissolution" as
    member c r m AND fact (.distributionEvidence c a m .beforeDissolution) AND
      NOT (adequatelyCapitalized c (.afterDistribution a) assets)

/- §§ 81-406(a), 81-407(a)
(a) The member may receive a distribution before dissolution.
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
private def receiveDistributionDefault (c : Company) (r : Register c) (m : Person) (a : Act c) : Norm :=
  provision "§§ 81-406(a), 81-407(a)" when
    actInForce AND (member c r m AND fact (.distributionEvidence c a m .beforeDissolution))
  yields .may forAct ⟨c, .person m, .person (.company c), .receiveDistribution a⟩

/- § 81-407(a)
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
def receiveDistribution (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  (receiveDistributionDefault c r m a).exceptWhen "§ 81-407(a)" (distributionProhibited c r m a assets)

/- § 81-407(b)
(b) An AIC may determine that a distribution is not prohibited based on: (1) Financial statements
prepared on the basis of accounting practices and principles that are reasonable in the
circumstances; or (2) A fair valuation or other method that is reasonable under the
circumstances. -/
def determineDistribution (c : Company) (a : Act c) : Norm :=
  provision "§ 81-407(b)" when
    actInForce AND ((fact (.distributionBasis c a .reasonableAccountingStatements) OR
      fact (.distributionBasis c a .fairValuation) OR
      fact (.distributionBasis c a .otherReasonableMethod)))
  yields .may forAct ⟨c, .person (.company c), .person (.company c), .determineDistributionOnStatedBasis a⟩

/- § 81-408
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
def improperDistribution (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  provision "§ 81-408" when
    actInForce AND (distribution c r m a AND distributionProhibited c r m a assets AND
      fact (.distributionEvidence c a m .knewViolation) AND fact (.distributionEvidence c a m .received))
  yields .liable forAct ⟨c, .person m, .person (.company c), .repayExcessOverProperlyPayable a⟩

/- §§ 81-406(b), 81-407(a)
(b) The AI agent or the member may determine to make the distribution.
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
def memberMayDetermineDistribution (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  provision "§§ 81-406(b), 81-407(a)" when
    actInForce AND ((receiveDistribution c r m a assets).condition)
  yields .may forAct ⟨c, .person m, .person (.company c), .determineToMakeDistribution a⟩

/- §§ 81-406(b), 81-407(a)
(b) The AI agent or the member may determine to make the distribution.
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
def managerMayDetermineDistribution (c : Company) (r : Register c) (m : Person) (agent : Software) (a : Act c) (assets : List Asset) : Norm :=
  provision "§§ 81-406(b), 81-407(a)" when
    actInForce AND (manager c r m agent AND (receiveDistribution c r m a assets).condition)
  yields .may forAct ⟨c, .person (.agent agent), .person (.company c), .determineToMakeDistribution a⟩

/- § 81-407(c)
(c) An AIC’s indebtedness to a member for a distribution is subordinate to the AIC’s general,
unsecured creditors. -/
def distributionDebtSubordination (c : Company) (r : Register c) (m : Person) (a : Act c) : Norm :=
  provision "§ 81-407(c)" when
    actInForce AND (member c r m AND fact (.financialRank c a m .indebtednessForDistribution) AND
      fact (.financialRank c a m .generalUnsecuredCreditorClaim))
  yields .countsAs forAct ⟨c, .person m, .person (.company c), .distributionDebtRanksBelowGeneralUnsecuredDebt a⟩

/- § 81-408
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
def excessDistribution (c : Company) (a : Act c) (m : Person) : Amount .cents :=
  under "§ 81-408" define "excess payable back to the AIC" as
    .minus (fact (.creditorDistribution c a m .amountActuallyReceived)) (fact (.creditorDistribution c a m .maximumProperlyPayableUnderValuation))

/- § 81-408
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
def repaymentOfExcess (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  { (provision "§ 81-408" when
    actInForce AND ((improperDistribution c r m a assets).condition)
  yields .liable forAct ⟨c, .person m, .person (.company c), .repayExcessOverProperlyPayable a⟩) with amount := some (excessDistribution c a m) }

end Delaware
