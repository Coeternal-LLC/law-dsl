import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-104
§ 81-104. Governing law. The law of this State governs: (1) The internal affairs of an AIC; (2)
The liability of a member for a debt, obligation, or other liability of an AIC; (3) All matters
arising out of or relating to any contract to which the AIC is a party, unless the contract
provides otherwise; and (4) The liability of the AIC in tort, unless principles governing choice
of law require otherwise. -/
def delawareGoverns (c : Company) (a : Act c) : Condition :=
  under "§ 81-104" define "Delaware governing law" as
    fact (.governing c a .internalAffairs) OR
    fact (.governing c a .memberLiabilityForCompanyDebt) OR (fact (.governing c a .companyPartyToContract) AND
      NOT (fact (.governing c a .contractChoosesOtherLaw))) OR (fact (.governing c a .companyTort) AND
      NOT (fact (.governing c a .choiceOfLawRequiresOtherLaw)))

/- § 81-105
§ 81-105. Principles of law and equity. The principles of law and equity supplement this chapter
except to the extent inconsistent with this chapter. -/
def supplementalLaw (c : Company) (a : Act c) (law : Provision) : Condition :=
  under "§ 81-105" define "supplemental law and equity" as
    fact (.equity c a law .applicablePrincipleOfLawOrEquity) AND NOT (fact (.equity c a law .inconsistentWithChapter))

end Delaware
