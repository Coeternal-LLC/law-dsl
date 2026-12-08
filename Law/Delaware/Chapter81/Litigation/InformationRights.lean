import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-705(a)
(a) The member may access any record maintained by the AIC. -/
def currentAccess (c : Company) (r : Register c) (p : Person) (rec : FileRecord c) : Condition :=
  under "§ 81-705(a)" define "member access to company record" as
    member c r p AND record c rec AND fact (.recordAccess c p rec .maintainedByCompany)

/- § 81-705(b),(e)
(b) Subject to subsection (e) of this section, on 10 days’ demand made in a record received by an
AIC, a former member may access the information the former member was entitled to access while a
member if: (1) The information pertains to the period during which the person was a member; and
(2) The person seeks the information in good faith.
(e) An AIC may impose reasonable restrictions and conditions on a former member’s access to and
use of information, including designating information confidential and imposing nondisclosure and
safeguarding obligations. -/
def formerMemberAccess (c : Company) (r : Register c) (p : Person) (rec : FileRecord c) : Condition :=
  under "§ 81-705(b),(e)" define "former member access after ten days" as
    NOT (member c r p) AND .asOf (fact (.accessDates c p rec .previouslyEntitledAt)) (currentAccess c r p rec) AND
    fact (.recordAccess c p rec .writtenDemandReceived) AND
    fact (.recordAccess c p rec .relatesToMembershipPeriod) AND
    fact (.recordAccess c p rec .seeksInGoodFaith) AND
    fact (.recordAccess c p rec .reasonableRestrictionsMet) AND atLeast .clock (.plus (fact (.accessDates c p rec .receivedDemandAt)) (number (10*1440)))

/- § 81-705(c)
(c) An AIC may charge a former member the reasonable costs of providing the information, limited
to the costs of labor and material. -/
def chargeForAccess (c : Company) (r : Register c) (p : Person) (rec : FileRecord c) : Norm :=
  { (provision "§ 81-705(c)" when
    actInForce AND (formerMemberAccess c r p rec)
  yields .may forAct ⟨c, .person (.company c), .person p, .chargeReasonableLaborAndMaterialCosts rec⟩) with amount := some (let cost := Term.plus (fact (.informationCosts c p rec .labor)) (fact (.informationCosts c p rec .material)); let reasonable := fact (.informationCosts c p rec .reasonableCost); .ifElse (.less cost reasonable) cost reasonable) }

/- § 81-705(f)
(f) A former member may sue to enforce the former member’s right to information in the Court of
Chancery. The Court of Chancery may summarily order the AIC to provide information. The Court of
Chancery may impose limitations or conditions on access to the information. -/
def enforceInformationRights (c : Company) (r : Register c) (p : Person) (rec : FileRecord c) : Norm :=
  provision "§ 81-705(f)" when
    actInForce AND (formerMemberAccess c r p rec)
  yields .may forAct ⟨c, .person p, .chancery, .sueToEnforceRightToInformation rec⟩

end Delaware
