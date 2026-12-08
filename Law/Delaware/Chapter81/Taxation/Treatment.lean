import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-801(1)
§ 81-801. Tax treatment. For purposes of any tax imposed by this State or any instrumentality,
agency, or political subdivision of this State: (1) An AIC is classified as a partnership; and
(2) The member is classified as a resident or nonresident partner using the same status as the
member has for federal income tax purposes. -/
def partnershipTaxTreatment (c : Company) (f : Formation c) : Norm :=
  provision "§ 81-801(1)" when
    actInForce AND (formed c f)
  yields .countsAs forAct ⟨c, .person (.company c), .state, .partnershipForStateTax⟩

/- § 81-801(2)
§ 81-801. Tax treatment. For purposes of any tax imposed by this State or any instrumentality,
agency, or political subdivision of this State: (1) An AIC is classified as a partnership; and
(2) The member is classified as a resident or nonresident partner using the same status as the
member has for federal income tax purposes. -/
def residentPartner (c : Company) (r : Register c) (m : Person) : Condition :=
  under "§ 81-801(2)" define "member treated as a resident partner" as
    member c r m AND fact (.federalTaxResidence m .residentForFederalIncomeTax)

end Delaware
