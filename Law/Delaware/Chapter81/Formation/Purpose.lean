import Law.Authorities.Delaware.Banking
import Law.Delaware.Chapter81.Formation.Certificate
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-203(a)
(a) An AIC may have any lawful purpose, regardless of whether for profit, except for the business
of banking as defined in § 126 of Title 8. -/
def permittedPurpose (c : Company) (a : Act c) : Condition :=
  under "§ 81-203(a)" define "lawful purpose except banking" as
    fact (.lawfulActivity c a .permittedUnderGoverningLaw) AND NOT (bankingBusiness c a)

/- § 81-204
§ 81-204. Powers. An AIC has the capacity to sue and be sued in the AIC’s own name and the power
to do all things necessary or convenient to carry on the AIC’s activities and affairs within the
AIC’s statement of purpose. -/
def companyPower (c : Company) (r : Register c) (a : Act c) : Norm :=
  provision "§ 81-204" when
    actInForce AND (formed c r.formation AND fact (.companyCapacity c a .necessaryOrConvenientToActivities) AND
      fact (.companyCapacity c a .withinStatementOfPurpose))
  yields .empowered forAct ⟨c, .person (.company c), .public, .carryOnActivityWithinPurpose a⟩

/- § 81-204
§ 81-204. Powers. An AIC has the capacity to sue and be sued in the AIC’s own name and the power
to do all things necessary or convenient to carry on the AIC’s activities and affairs within the
AIC’s statement of purpose. -/
def sueOrBeSued (c : Company) (f : Formation c) (s : Suit c) : Norm :=
  provision "§ 81-204" when
    actInForce AND (formed c f)
  yields .empowered forAct ⟨c, .person (.company c), .public, .sueOrBeSuedInOwnName s⟩

end Delaware
