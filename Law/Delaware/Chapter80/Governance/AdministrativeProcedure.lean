import Law.Delaware.Calendar
import Law.Delaware.Chapter80.Admission.Approval
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- 29 Del. C. § 10102(7); draft § 8004(b)
(7) “Regulation” means any statement of law, procedure, policy, right, requirement or prohibition
formulated and promulgated by an agency as a rule or standard, or as a guide for the decision of
cases thereafter by it or by any other agency, authority or court. Such statements do not include
locally operative highway signs or markers, or an agency’s explanation of or reasons for its
decision of a case, advisory ruling or opinion given upon a hypothetical or other stated fact
situation or terms of an injunctive order or license. -/
def apaRegulation (c : Company) (law : Provision) : Condition :=
  under "29 Del. C. § 10102(7); draft § 8004(b)" define "regulation under the APA" as
    fact (.apaInstrument c law .formulatedAndPromulgatedByAgency) AND
    fact (.apaInstrument c law .statementOfLawPolicyRightProcedureRequirementOrProhibition) AND
    fact (.apaInstrument c law .ruleStandardOrGuideForFutureDecisions) AND
    NOT (fact (.apaInstrument c law .localTrafficMarker) OR
    fact (.apaInstrument c law .explanationOfCaseDecision) OR
    fact (.apaInstrument c law .advisoryOnHypothetical) OR
    fact (.apaInstrument c law .injunctionOrLicenseTerms) OR
    fact (.apaInstrument c law .adoptedForSandboxAdministrationByCommittee) OR
    fact (.apaInstrument c law .emergencySandboxRuleByAdministrator))

/- 29 Del. C. § 10102(3); draft § 8004(c)
(3) “Case” or “case decision” means any agency proceeding or determination that a named party as
a matter of past or present fact, or of threatened or contemplated private action, is or is not
in violation of a law or regulation, or is or is not in compliance with any existing requirement
for obtaining a license or other right or benefit. Such administrative adjudications include,
without limitation, those of a declaratory nature respecting the payment of money or resulting in
injunctive relief requiring a named party to act or refrain from acting or threatening to act in
some way required or forbidden by law or regulation under which the agency is operating. -/
def apaCaseDecision (c : Company) (s : Suit c) : Condition :=
  under "29 Del. C. § 10102(3); draft § 8004(c)" define "case decision" as
    fact (.caseDecisionEntry c s .agencyDetermination) AND
    fact (.caseDecisionEntry c s .namedParty) AND
    fact (.caseDecisionEntry c s .pastPresentFactOrThreatenedPrivateAction) AND
    fact (.caseDecisionEntry c s .violationOrLicenseOrBenefitCompliance) AND
      NOT (fact (.caseDecisionEntry c s .relatedToSandboxImplementationByAdministratorOrCommittee))

/- § 8004(a)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
def adoptImplementingRules (c : Company) : Norm :=
  provision "§ 8004(a)" when
    actInForce
  yields .empowered forAct ⟨c, .committee, .public, .adoptImplementingRules⟩

/- § 8004(a)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
def adoptEmergencyImplementingRules (c : Company) : Norm :=
  provision "§ 8004(a)" when
    actInForce
  yields .empowered forAct ⟨c, .administrator, .public, .adoptEmergencyImplementingRules⟩

/- § 8004(a)(2)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
def emergencyRuleEffective (c : Company) (law : Provision) : Condition :=
  under "§ 8004(a)(2)" define "emergency rule in effect" as
    let start := fact (.emergencyDate c law .administratorAdoptedAt)
    actInForce AND fact (.apaInstrument c law .emergencySandboxRuleByAdministrator) AND atLeast .clock start AND
    (fact (.emergencyRule c law .adoptedByCommittee) OR .less .clock (.plus start (number (60*1440))))

/- §§ 8004(c), 8006(h), 8009(e)(3)
(c) A decision by the Sandbox Administrator or Sandbox Committee related to the implementation,
administration, or enforcement of the regulatory sandbox is not a case decision, as defined under
§ 10102 of Title 29, and is not subject to the procedural requirements of, or judicial review
under, the Administrative Procedures Act, Chapter 101 of Title 29.
(h) The Sandbox Committee’s decision to grant or deny an eligible sandbox applicant’s application
to participate in the regulatory sandbox is not subject to judicial review under the
Administrative Procedures Act, Chapter 101 of Title 29, as provided under § 8004(c) of this
title, or otherwise appealable.
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
def committeeDecisionFinal (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§§ 8004(c), 8006(h), 8009(e)(3)" define "committee decision outside APA review and other appeal" as
    (approval c o app OR fact (.appealBody c o app .finalApprovalOrDenialByCommittee) OR
      fact (.appealBody c o app .suspensionOrRevocationByCommittee))

end Delaware
