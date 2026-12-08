import Law.Delaware.Chapter81.General.Capitalization
import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-402(a)
(a) The member must make an initial contribution of cash or cash equivalents sufficient to
adequately capitalize the AIC. -/
def initialContributionPerformed (c : Company) (r : Register c) (m : Person) (a : Act c) (assets inventory : List Asset) : Condition :=
  under "§ 81-402(a)" define "initial contribution satisfies the capital requirement" as
    member c r m AND fact (.contributionEvidence c a m assets .assetsContributedByMemberToCompany) AND
    fact (.contributionEvidence c a m assets .coversAllAssetsInContribution) AND .literal (!assets.isEmpty) AND
    together (assets.map (fun asset => cash asset OR cashEquivalent asset)) AND
    adequatelyCapitalized c (.afterContribution a) inventory

/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
def initialContribution (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-402" when
    actInForce AND (member c r m)
  yields .must forAct ⟨c, .person m, .person (.company c), .contributeCashOrEquivalentsSufficientToCapitalize⟩

/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
def maintainCapital (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-402" when
    actInForce AND (member c r m)
  yields .must forAct ⟨c, .person m, .person (.company c), .maintainAdequateCapital⟩

/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
def additionalProperty (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-402" when
    actInForce AND (member c r m)
  yields .may forAct ⟨c, .person m, .person (.company c), .contributeAdditionalProperty⟩

/- § 81-402(c)
(c) A member must make additional contributions of property to the AIC to the extent the
operating agreement requires. -/
def agreementContribution (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  provision "§ 81-402(c)" when
    actInForce AND (member c r m AND fact (.contributionEvidence c a m assets .operatingAgreementRequiresContribution))
  yields .must forAct ⟨c, .person m, .person (.company c), .contributePropertyRequiredByAgreement a⟩

/- § 81-403(a),(b)
(a) A member is liable to the AIC for any contribution required by § 81-402 of this title.
(b) The member’s dissolution, termination, or other inability to perform does not excuse the
contribution obligation. -/
def contributionLiability (c : Company) (r : Register c) (m : Person) (a : Act c) (assets : List Asset) : Norm :=
  provision "§ 81-403(a),(b)" when
    actInForce AND ((agreementContribution c r m a assets).condition)
  yields .liable forAct ⟨c, .person m, .person (.company c), .answerForRequiredContribution a⟩

/- § 81-403(c)
(c) A creditor of the AIC may enforce the contribution obligation on behalf of the AIC. -/
def creditorEnforcement (c : Company) (r : Register c) (m creditor : Person) (a : Act c) (assets : List Asset) : Norm :=
  provision "§ 81-403(c)" when
    actInForce AND ((contributionLiability c r m a assets).condition AND fact (.creditorRelationship c creditor .owedDebt))
  yields .may forAct ⟨c, .person creditor, .person m, .enforceContributionForCompany a⟩

end Delaware
