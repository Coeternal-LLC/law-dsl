import Law.Delaware.Chapter81.General.Capitalization
import Law.Delaware.Chapter81.General.Knowledge

namespace Delaware
open Legislation

/- § 81-303(d)
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
def liableForMisuse (c : Company) (r : Register c) (ctx : KnowledgeContext c) (a : Act c) (m : Person) : Condition :=
  under "§ 81-303(d)" define "member personally liable for this act" as
    .asOf (fact (.actClock c a .occurredAt)) (member c r m AND
     (fact (.misconduct c a m .usedCompanyForFraud) OR
     (fact (.misconduct c a m .usedCompanyForViolation) AND willfulViolation c r ctx a m) OR
     (fact (.misconduct c a m .causedOrAllowedBusiness) AND fact (.misconduct c a m .outsidePurpose) AND
     (knows c r ctx.filing ctx.designator m ctx.agent (.outsidePurpose c a) OR
       fact (.misconduct c a m .shouldHaveKnownOutsidePurpose)))))

/- § 81-303(c),(d)
(c) The member is not liable for any act or omission that the AIC takes or fails to take, or that
another person takes or fails to take at the direction of the AIC, solely on the basis that the
AIC was an instrumentality of the member or under principles of agency law if the AIC at the time
of the alleged action or omission was adequately capitalized.
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
def liabilityShield (c : Company) (r : Register c) (ctx : KnowledgeContext c) (s : Suit c) (a : Act c) (m : Person) (assets : List Asset) : Condition :=
  under "§ 81-303(c),(d)" define "member liability shield for this claim and act" as
    fact (.theory c s a m .actionAgainstMember) AND fact (.theory c s a m .solelyInstrumentalityOrAgency) AND
    fact (.theory c s a m .companyActOrActAtItsDirection) AND
    .asOf (fact (.actClock c a .occurredAt)) (member c r m AND adequatelyCapitalized c (.atAct a) assets) AND
    NOT (liableForMisuse c r ctx a m)

/- § 81-302(b)
(b) A member is not an agent of an AIC solely by reason of being a member. -/
def noAgencyFromMembershipAlone (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-302(b)" when
    actInForce AND (member c r m)
  yields .countsAs forAct ⟨c, .person m, .person (.company c), .membershipAloneConfersNoAgency⟩

/- § 81-303(a)
(a) A debt, obligation, or other liability of an AIC is solely the debt, obligation, or other
liability of the AIC. The member is not personally liable, directly or indirectly, by way of
contribution or otherwise, for a debt, obligation, or other liability of the AIC solely by reason
of being or acting as a member. This subsection applies regardless of the dissolution of the AIC. -/
def separateCompanyDebts (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-303(a)" when
    actInForce AND (member c r m)
  yields .countsAs forAct ⟨c, .person m, .person (.company c), .membershipAloneCreatesNoPersonalLiability⟩

/- § 81-303(d)
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
def memberMisuseLiability (c : Company) (r : Register c) (ctx : KnowledgeContext c) (m : Person) (a : Act c) : Norm :=
  provision "§ 81-303(d)" when
    actInForce AND (liableForMisuse c r ctx a m)
  yields .liable forAct ⟨c, .person m, .person (.company c), .answerPersonallyForCompanyMisuse a⟩

/- § 81-303(c)
(c) The member is not liable for any act or omission that the AIC takes or fails to take, or that
another person takes or fails to take at the direction of the AIC, solely on the basis that the
AIC was an instrumentality of the member or under principles of agency law if the AIC at the time
of the alleged action or omission was adequately capitalized. -/
def memberInstrumentalityShield (c : Company) (r : Register c) (ctx : KnowledgeContext c) (m : Person) (a : Act c) (s : Suit c) (assets : List Asset) : Norm :=
  provision "§ 81-303(c)" when
    actInForce AND (liabilityShield c r ctx s a m assets)
  yields .countsAs forAct ⟨c, .person m, .person (.company c), .shieldAgainstSoleInstrumentalityOrAgencyTheory s⟩

end Delaware
