import Law.Delaware.Chapter81.Management.Manager
import Law.Delaware.Chapter81.Taxation.Assessment

namespace Delaware
open Legislation

/- § 81-102(7)
(7) “Covered proceeding” means a civil or administrative action, suit, or proceeding arising out
of or related to the business of the AIC or where the member or member representative is a
necessary party. -/
def coveredProceeding (c : Company) (r : Register c) (s : Suit c) (m : Person) (h : Human) : Condition :=
  under "§ 81-102(7)" define "covered proceeding" as
    (fact (.proceedingFacts c s .civil) OR fact (.proceedingFacts c s .administrative)) AND
    (fact (.proceedingFacts c s .concernsBusinessOfCompany) OR
     (member c r m AND fact (.necessaryParty c s m .necessaryInSuit)) OR
     (representative c r m h AND fact (.necessaryParty c s (.individual h) .necessaryInSuit)))

/- §§ 81-702, 81-802(h)
§ 81-702. Action by member in the name of the AIC. Only the member may initiate and maintain an
action in the name of the AIC to enforce the rights of the AIC.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
def actionForCompany (c : Company) (r : Register c) (m : Person) (s : Suit c) (tax : TaxPeriod c) : Norm :=
  provision "§§ 81-702, 81-802(h)" when
    actInForce AND (member c r m AND fact (.suitPurpose c s m .enforceCompanyRights) AND
      fact (.suitPurpose c s m .broughtInCompanyName) AND (NOT (fact (.suitForum c s .courtInDelaware)) OR
      (.literal (decide (r.formation = tax.formation)) AND inTaxGoodStanding c tax)))
  yields .may forAct ⟨c, .person m, .person (.company c), .sueInCompanyName s⟩

/- § 81-703
§ 81-703. Action by member against the AIC. The member may initiate and maintain an action
against the AIC to enforce the member’s rights and protect the member’s interests, including
rights and interests under the operating agreement or this chapter or arising independently of
the membership relationship. -/
def actionAgainstCompany (c : Company) (r : Register c) (m : Person) (s : Suit c) : Norm :=
  provision "§ 81-703" when
    actInForce AND (member c r m AND fact (.suitPurpose c s m .enforceOrProtectMemberRights))
  yields .may forAct ⟨c, .person m, .person (.company c), .sueCompany s⟩

/- § 81-904
§ 81-904. Consent to jurisdiction; service of process. (a) By becoming a member or accepting
appointment as a member representative, a person irrevocably consents in connection with any
covered proceeding to: (1) Personal jurisdiction in any court located in this State for any
covered proceeding; and (2) The appointment of the AIC’s registered agent, or the Secretary of
State if the AIC does not have a registered agent, as an agent for service of process. (b) This
section applies whether or not the person continues to be a member or member representative when
the covered proceeding is commenced. -/
def consentByMembership (c : Company) (r : Register c) (s : Suit c) (p m : Person) (h : Human) : Condition :=
  under "§ 81-904" define "irrevocable jurisdictional consent in this covered proceeding" as
    coveredProceeding c r s m h AND .asOf (fact (.historicalRole c s p .roleDate))
     (member c r p OR (.literal (p == .individual h) AND representative c r m h AND
       fact (.appointment c m h .acceptedAppointment)))

/- § 81-904
§ 81-904. Consent to jurisdiction; service of process. (a) By becoming a member or accepting
appointment as a member representative, a person irrevocably consents in connection with any
covered proceeding to: (1) Personal jurisdiction in any court located in this State for any
covered proceeding; and (2) The appointment of the AIC’s registered agent, or the Secretary of
State if the AIC does not have a registered agent, as an agent for service of process. (b) This
section applies whether or not the person continues to be a member or member representative when
the covered proceeding is commenced. -/
def personalJurisdiction (c : Company) (r : Register c) (s : Suit c) (p m : Person) (h : Human) : Norm :=
  provision "§ 81-904" when
    actInForce AND (consentByMembership c r s p m h)
  yields .countsAs forAct ⟨c, .person p, .state, .consentToDelawareJurisdiction s⟩

/- § 81-904(a)(2)
(a) By becoming a member or accepting appointment as a member representative, a person
irrevocably consents in connection with any covered proceeding to: (1) Personal jurisdiction in
any court located in this State for any covered proceeding; and (2) The appointment of the AIC’s
registered agent, or the Secretary of State if the AIC does not have a registered agent, as an
agent for service of process. -/
def consentToSecretaryService (c : Company) (r : Register c) (s : Suit c) (p m : Person) (h : Human) : Norm :=
  provision "§ 81-904(a)(2)" when
    actInForce AND (consentByMembership c r s p m h AND NOT (fact (.courtService c s p .companyHasRegisteredAgent)))
  yields .countsAs forAct ⟨c, .person p, .secretary, .appointSecretaryForService s⟩

end Delaware
