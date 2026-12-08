import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- §§ 81-108(a), 81-109(b)
(a) An AIC must maintain in this State: (1) A registered office that is different from the
principal place of business of the AIC or the member; and (2) A registered agent for service of
process on the AIC.
(b) Qualifications of registered agent. (1) A registered agent must serve as registered agent for
more than 50 entities that are not AICs. (2) A registered agent must: a. Maintain a Delaware
business license; b. Have a business office in this State that is generally open during normal
business hours to accept service of process and perform the functions of a registered agent
required by this chapter; and c. Have an officer, director, or managing agent who is an
individual generally present at the office during normal business hours. (3) A registered agent
must not operate solely through a virtual office, mail forwarding service, or similar mechanism
that would enable the registered agent to operate solely by means of remote communication. -/
def servingAgent (c : Company) (agent : Org) : Condition :=
  under "§§ 81-108(a), 81-109(b)" define "designated and qualified registered agent" as
    fact (.registeredAgent c agent .designatedForService) AND qualifiedRegisteredAgent agent

/- § 81-109(a)
(a) Every registered agent must: (1) Accept service of process and other communications directed
to the AIC and forward them to the AIC and the member representative; (2) Forward the statement
for the annual tax or an electronic notification using an approved form; (3) Provide the
Secretary of State with the current contact information requested by the Secretary of State; (4)
Comply with guidelines, rules, or regulations established by the Secretary of State regarding the
verification of both the identity of the registered agent’s communications contacts and
individuals for which the registered agent maintains a record for the reduction of risk of
unlawful business purposes; and (5) Retain in easily accessible form contacts for the AIC and
member representative. -/
def forwardServiceToCompanyAndRepresentative (c : Company) (agent : Org) : Norm :=
  provision "§ 81-109(a)" when
    actInForce AND (servingAgent c agent)
  yields .must forAct ⟨c, .person (.organization agent), .person (.company c), .forwardServiceToCompanyAndRepresentative⟩

/- § 81-109(a)
(a) Every registered agent must: (1) Accept service of process and other communications directed
to the AIC and forward them to the AIC and the member representative; (2) Forward the statement
for the annual tax or an electronic notification using an approved form; (3) Provide the
Secretary of State with the current contact information requested by the Secretary of State; (4)
Comply with guidelines, rules, or regulations established by the Secretary of State regarding the
verification of both the identity of the registered agent’s communications contacts and
individuals for which the registered agent maintains a record for the reduction of risk of
unlawful business purposes; and (5) Retain in easily accessible form contacts for the AIC and
member representative. -/
def forwardAnnualTaxStatement (c : Company) (agent : Org) : Norm :=
  provision "§ 81-109(a)" when
    actInForce AND (servingAgent c agent)
  yields .must forAct ⟨c, .person (.organization agent), .person (.company c), .forwardAnnualTaxStatement⟩

/- § 81-109(a)
(a) Every registered agent must: (1) Accept service of process and other communications directed
to the AIC and forward them to the AIC and the member representative; (2) Forward the statement
for the annual tax or an electronic notification using an approved form; (3) Provide the
Secretary of State with the current contact information requested by the Secretary of State; (4)
Comply with guidelines, rules, or regulations established by the Secretary of State regarding the
verification of both the identity of the registered agent’s communications contacts and
individuals for which the registered agent maintains a record for the reduction of risk of
unlawful business purposes; and (5) Retain in easily accessible form contacts for the AIC and
member representative. -/
def provideCurrentContactInformation (c : Company) (agent : Org) : Norm :=
  provision "§ 81-109(a)" when
    actInForce AND (servingAgent c agent)
  yields .must forAct ⟨c, .person (.organization agent), .person (.company c), .provideCurrentContactInformation⟩

/- § 81-109(a)
(a) Every registered agent must: (1) Accept service of process and other communications directed
to the AIC and forward them to the AIC and the member representative; (2) Forward the statement
for the annual tax or an electronic notification using an approved form; (3) Provide the
Secretary of State with the current contact information requested by the Secretary of State; (4)
Comply with guidelines, rules, or regulations established by the Secretary of State regarding the
verification of both the identity of the registered agent’s communications contacts and
individuals for which the registered agent maintains a record for the reduction of risk of
unlawful business purposes; and (5) Retain in easily accessible form contacts for the AIC and
member representative. -/
def verifyContactsUnderSecretaryRules (c : Company) (agent : Org) : Norm :=
  provision "§ 81-109(a)" when
    actInForce AND (servingAgent c agent)
  yields .must forAct ⟨c, .person (.organization agent), .person (.company c), .verifyContactsUnderSecretaryRules⟩

/- § 81-109(a)
(a) Every registered agent must: (1) Accept service of process and other communications directed
to the AIC and forward them to the AIC and the member representative; (2) Forward the statement
for the annual tax or an electronic notification using an approved form; (3) Provide the
Secretary of State with the current contact information requested by the Secretary of State; (4)
Comply with guidelines, rules, or regulations established by the Secretary of State regarding the
verification of both the identity of the registered agent’s communications contacts and
individuals for which the registered agent maintains a record for the reduction of risk of
unlawful business purposes; and (5) Retain in easily accessible form contacts for the AIC and
member representative. -/
def retainAccessibleContacts (c : Company) (agent : Org) : Norm :=
  provision "§ 81-109(a)" when
    actInForce AND (servingAgent c agent)
  yields .must forAct ⟨c, .person (.organization agent), .person (.company c), .retainAccessibleContacts⟩

/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
def issueComplianceGuidelines (c : Company) : Norm :=
  provision "§ 81-110(a)" when
    actInForce
  yields .may forAct ⟨c, .secretary, .public, .issueComplianceGuidelines⟩

/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
def requirePrescribedForms (c : Company) : Norm :=
  provision "§ 81-110(a)" when
    actInForce
  yields .may forAct ⟨c, .secretary, .public, .requirePrescribedForms⟩

/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
def requireCoverSheet (c : Company) : Norm :=
  provision "§ 81-110(a)" when
    actInForce
  yields .may forAct ⟨c, .secretary, .public, .requireCoverSheet⟩

/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
def establishAndChargeFilingFees (c : Company) : Norm :=
  provision "§ 81-110(a)" when
    actInForce
  yields .may forAct ⟨c, .secretary, .public, .establishAndChargeFilingFees⟩

/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
def publishRegisteredAgentList (c : Company) : Norm :=
  provision "§ 81-110(a)" when
    actInForce
  yields .may forAct ⟨c, .secretary, .public, .publishRegisteredAgentList⟩

/- § 81-110(c)
(c) The Secretary of State may refuse to make a filing if: (1) The filer has failed to comply
with this chapter; (2) The Secretary of State has prescribed the use of a form and the filing
does not follow the form; or (3) The Secretary of State has established a fee for the filing and
the filer has not paid the fee. -/
def mayRefuseFiling (c : Company) (f : Filing c) (p : Person) : Norm :=
  provision "§ 81-110(c)" when
    actInForce AND (fact (.filingRefusal c f p .filerNoncompliance) OR (fact (.filingDelivery c f p .formPrescribed) AND
      NOT (fact (.filingDelivery c f p .usedPrescribedForm))) OR fact (.filingRefusal c f p .prescribedFeeUnpaid))
  yields .may forAct ⟨c, .secretary, .person p, .refuseFiling f⟩

/- § 81-108(f)
(f) A registered agent may resign and appoint a successor registered agent by filing a
certificate stating that the registered agent resigns and providing the name and address of the
successor registered agent. The certificate must attach a statement approving the change of
registered agent. On filing, the successor registered agent becomes the AIC’s registered agent,
and the office of the successor registered agent becomes the AIC’s registered office. -/
def successorAgent (c : Company) (oldAgent newAgent : Org) (f : Filing c) : Condition :=
  under "§ 81-108(f)" define "appointment of successor registered agent" as
    servingAgent c oldAgent AND qualifiedRegisteredAgent newAgent AND effectiveFiling c f AND
      fact (.agentReplacement c oldAgent newAgent f .statesResignation) AND
    fact (.agentReplacement c oldAgent newAgent f .statesSuccessorNameAndAddress) AND
    fact (.agentReplacement c oldAgent newAgent f .attachesApprovingStatement)

/- § 81-108(d)
(d) A registered agent may change the registered office of an AIC the registered agent represents
by filing a certificate, signed by the registered agent, identifying the previous registered
office and the new registered office. -/
def agentChangesOffice (c : Company) (agent : Org) (f : Filing c) : Norm :=
  provision "§ 81-108(d)" when
    actInForce AND (servingAgent c agent AND fact (.agentChanges c agent f .changedOffice) AND
      fact (.agentChanges c agent f .identifiesOldAndNewOffice) AND
      fact (.agentChanges c agent f .agentSigned) AND effectiveFiling c f)
  yields .may forAct ⟨c, .person (.organization agent), .person (.company c), .changeRegisteredOffice f⟩

/- § 81-108(e)
(e) If the registered agent changes the registered agent’s name, the registered agent must file a
certificate identifying the previous name, the new name, and the registered office. -/
def agentNameChange (c : Company) (agent : Org) (f : Filing c) : Norm :=
  provision "§ 81-108(e)" when
    actInForce AND (servingAgent c agent AND fact (.agentChanges c agent f .changedName))
  yields .must forAct ⟨c, .person (.organization agent), .secretary, .fileCertificateGivingOldNewNameAndOffice f⟩

/- § 81-108(c)
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change. -/
def companyNotifiesAgent (c : Company) (r : Register c) (m : Person) (agent : Org) (f : Filing c) : Norm :=
  { (provision "§ 81-108(c)" when
    actInForce AND (member c r m AND servingAgent c agent AND fact (.agentChanges c agent f .contactDataChanged))
  yields .must forAct ⟨c, .person (.company c), .person (.organization agent), .reportChangeOfRequiredInformation f⟩) with schedule := .byTime (.plus (fact (.changedAt c agent f .contactDataChangedAt)) (number (5*1440))) }

/- § 81-108(c)
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change. -/
def memberNotifiesAgent (c : Company) (r : Register c) (m : Person) (agent : Org) (f : Filing c) : Norm :=
  { (provision "§ 81-108(c)" when
    actInForce AND (member c r m AND servingAgent c agent AND fact (.agentChanges c agent f .contactDataChanged))
  yields .must forAct ⟨c, .person m, .person (.organization agent), .reportChangeOfRequiredInformation f⟩) with schedule := .byTime (.plus (fact (.changedAt c agent f .contactDataChangedAt)) (number (5*1440))) }

/- § 81-110(e)
(e) Any of the following establish good cause for an order barring any person from serving as a
registered agent or as an officer, director, or managing agent of a registered agent: (1) Failing
to comply with this chapter or the Secretary of State’s guidelines, rules, or regulations after
notice and an opportunity to cure; (2) The conviction of a person serving as a registered agent
or any officer, director, or managing agent of a registered agent of a felony or any crime
involving dishonesty, fraud, or moral turpitude; or (3) Conduct that is intended, or that would
reasonably be expected, to deceive or defraud the public. -/
def groundsToBarAgent (c : Company) (s : Suit c) (p : Person) : Condition :=
  under "§ 81-110(e)" define "good cause to bar a registered agent or responsible officer" as
    fact (.agentBar c s p .agentFailedRequiredDuties) OR
    fact (.agentBar c s p .felonyConviction) OR
    fact (.agentBar c s p .convictionDishonestyFraudOrMoralTurpitude) OR
    fact (.agentBar c s p .intendedOrReasonablyExpectedDeception)

/- § 81-110(f)
(f) If the Court of Chancery enters an order barring a person from acting as a registered agent,
the Secretary of State must give notice to each AIC and each member representative using their
last known contact information. -/
def noticeOfBarOrder (c : Company) (s : Suit c) (p : Person) : Norm :=
  provision "§ 81-110(f)" when
    actInForce AND (fact (.agentBar c s p .courtEnteredBarOrder))
  yields .must forAct ⟨c, .secretary, .person (.company c), .notifyEachCompanyAndMemberRepresentativeAtLastKnownContact s⟩

end Delaware
