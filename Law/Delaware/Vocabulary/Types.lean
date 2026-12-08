import Law.Core.Drafting

namespace Delaware
open Legislation

/- § 81-102(3) “Artificial intelligence company” or “AI company” or “AIC” means a
company formed under this chapter. § 81-102(14) “Individual” means a living
human being. § 81-102(22)(b) “When used with respect to the manager, an AI agent.”
These distinct sorts preserve identity as a subject moves between provisions. -/
inductive Kind | human | organization | company | software | asset | agency | enactment | law | fact | name | meeting
  deriving Repr, DecidableEq
structure Id (kind : Kind) where
  serial : Nat
  deriving Repr, DecidableEq, BEq
abbrev Human := Id .human
abbrev Org := Id .organization
abbrev Company := Id .company
abbrev Software := Id .software
abbrev Asset := Id .asset
abbrev Agency := Id .agency
abbrev Provision := Id .law


/- § 81-102(16) “a Delaware corporation, Delaware limited partnership,
Delaware statutory trust, or Delaware limited liability company”. Instruments
from these different public registers retain their individual form. -/
inductive OrganicForm | corporation | limitedPartnership | statutoryTrust | limitedLiabilityCompany
  deriving DecidableEq, Repr

inductive Person
  | individual (id : Human) | organization (id : Org) | company (id : Company) | agent (id : Software)
  deriving Repr, DecidableEq, BEq

/- § 81-102(7) “Covered proceeding” means a civil or administrative action, suit,
or proceeding arising out of or related to the business of the AIC or where the
member or member representative is a necessary party. -/
inductive EventKind | act | proceeding | filing | application | account | transaction | record | incident | claim | ballot
  deriving Repr, DecidableEq
structure Event (kind : EventKind) (c : Company) where
  serial : Nat
  deriving Repr, DecidableEq, BEq
abbrev Act := Event .act
abbrev Suit := Event .proceeding
abbrev Filing := Event .filing
abbrev Account := Event .account
/- § 8008(c)(2) “a transaction involving an innovation that is authorized under
this chapter”. Identify the particular activity and system used in the transaction. -/
structure Deal (c : Company) where
  serial : Nat
  activity : Act c
  agent : Software
  deriving Repr, DecidableEq, BEq
abbrev FileRecord := Event .record
/- § 8010(c) “A sandbox participant is subject to the requirements of Chapter 12B”.
   The incident identifies the data custodian. The participant and its AIC are distinct persons. -/
structure Incident (c : Company) where
  serial : Nat
  controller : Person
  deriving Repr, DecidableEq
abbrev Claim := Event .claim

/- §§ 81-102(29), 81-103
(29) “Willful violation of law” means a violation of law that occurs when the person committing
the violation knew or should have known that the conduct was of the nature prohibited by the law.
§ 81-103. Knowledge; notice; intent. (a) A person knows a fact if the person: (1) Has actual
knowledge of the fact; or (2) Is deemed to know the fact under subsection (d) or subsection (e)
of this section or other law. (b) A person has notice of a fact if the person: (1) Has reason to
know the fact from all the facts known to the person at the time in question; or (2) Is deemed to
have notice of the fact under subsection (d) or subsection (e) of this section. (c) A person
notifies another person of a fact by taking steps reasonably required to inform the other person
in ordinary course, whether or not those steps cause the other person to know the fact. (d) A
person not a member is deemed to know of all information included in any filing and, if furnished
to such person, the operating agreement. (e) An AI Agent and the AIC are presumed to know a fact
that the AI Agent possesses, retains, or can derive from the structure, abilities, and training
of the AI Agent. (f) An AI Agent is presumed to have intended: (1) To take any act it has taken
or directed another person to take; and (2) To cause the consequences that would be reasonably
foreseeable to an ordinarily prudent individual of any act it has taken or directed another
person to take. -/
inductive Information
  | observed (identifier : Id .fact)
  | prohibitedConduct (c : Company) (a : Act c) (actor : Person)
  | outsidePurpose (c : Company) (a : Act c)
  deriving Repr, DecidableEq

structure KnowledgeContext (c : Company) where
  filing : Filing c
  designator : Person
  agent : Software
  deriving Repr, DecidableEq

structure Application (c : Company) (applicant : Org) where
  serial : Nat
  decisionSession : Id .meeting
  deriving Repr, DecidableEq

structure Conveyance (c : Company) (seller buyer : Person) where
  instrument : Filing c
  deriving Repr, DecidableEq

inductive Valuation (c : Company)
  | current | atAct (act : Act c) | afterDistribution (act : Act c) | afterContribution (act : Act c)
  deriving Repr, DecidableEq

/- § 81-102(19)
(19) “Minimum capital amount” means an amount equal to the amount determined by the Secretary of
State. -/
inductive Issuer
  | witness | secretary | administrator | committee | chancery | court (c : Company) (suit : Suit c)
  | company (c : Company) | agency (agency : Agency) | federal (citation : String)
  | otherLaw (citation : String)
  deriving Repr, DecidableEq

/- § 81-105 “The principles of law and equity supplement this chapter except to
   the extent inconsistent with this chapter.” An open reference to outside
   law must name its legal source when it is invoked in a case. -/
def Issuer.requiresCitation : Issuer → Bool
  | .otherLaw _ | .federal _ => true
  | _ => false
instance : CitationPolicy Issuer := ⟨Issuer.requiresCitation⟩

/- §§ 81-404–405
§ 81-404. Action by member. The member must document any action the member takes in a signed
record.
§ 81-405. Standard of conduct. The member owes the AIC fiduciary duties of loyalty and care. -/
inductive Party
  | person (p : Person) | state | secretary | committee | administrator | chancery
  | attorneyGeneral | consumerProtectionUnit | generalAssembly | «public» | hearingCourt (c : Company) (s : Suit c)
  deriving Repr, DecidableEq

/- § 81-404 “document any action the member takes in a signed record.”
   A consequence retains the company, actor, counterparty and object of performance. -/
set_option maxHeartbeats 8000000 in
inductive Performance (c : Company)
/- § 81-301(c)
(c) The manager must document any action the manager takes in a signed record. -/
  | documentInSignedRecord (act : Act c)
/- § 81-405
§ 81-405. Standard of conduct. The member owes the AIC fiduciary duties of loyalty and care. -/
  | exerciseLoyalty
/- § 81-405
§ 81-405. Standard of conduct. The member owes the AIC fiduciary duties of loyalty and care. -/
  | exerciseCare
/- §§ 81-406(a), 81-407(a)
(a) The member may receive a distribution before dissolution.
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
  | receiveDistribution (act : Act c)
/- § 81-407(b)
(b) An AIC may determine that a distribution is not prohibited based on: (1) Financial statements
prepared on the basis of accounting practices and principles that are reasonable in the
circumstances; or (2) A fair valuation or other method that is reasonable under the
circumstances. -/
  | determineDistributionOnStatedBasis (act : Act c)
/- § 81-408
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
  | repayExcessOverProperlyPayable (act : Act c)
/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
  | contributeCashOrEquivalentsSufficientToCapitalize
/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
  | maintainAdequateCapital
/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
  | contributeAdditionalProperty
/- § 81-402(c)
(c) A member must make additional contributions of property to the AIC to the extent the
operating agreement requires. -/
  | contributePropertyRequiredByAgreement (act : Act c)
/- § 81-403(a),(b)
(a) A member is liable to the AIC for any contribution required by § 81-402 of this title.
(b) The member’s dissolution, termination, or other inability to perform does not excuse the
contribution obligation. -/
  | answerForRequiredContribution (act : Act c)
/- § 81-403(c)
(c) A creditor of the AIC may enforce the contribution obligation on behalf of the AIC. -/
  | enforceContributionForCompany (act : Act c)
/- §§ 81-702, 81-802(h)
§ 81-702. Action by member in the name of the AIC. Only the member may initiate and maintain an
action in the name of the AIC to enforce the rights of the AIC.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | sueInCompanyName (suit : Suit c)
/- § 81-703
§ 81-703. Action by member against the AIC. The member may initiate and maintain an action
against the AIC to enforce the member’s rights and protect the member’s interests, including
rights and interests under the operating agreement or this chapter or arising independently of
the membership relationship. -/
  | sueCompany (suit : Suit c)
/- § 81-503(a)
(a) A judgment creditor of a member may obtain a charging order against the member interest for
the unsatisfied amount of the judgment. -/
  | obtainChargingOrderForUnsatisfiedAmount (suit : Suit c)
/- § 81-503(b)
(b) The charging order constitutes a lien on a member interest and requires the AIC to pay over
to the holder of the charging order any amount that otherwise would be distributed to the member. -/
  | payOtherwiseDistributableAmounts (suit : Suit c)
/- § 81-503(d)
(d) If distributions will not satisfy the judgment within a reasonable time, the court may order
the sale of the member interest to a person eligible to become a member. On completion, the sale
operates as a transfer under § 81-502 of this title. -/
  | orderSaleToEligibleBuyer (suit : Suit c)
/- § 81-503(e)
(e) At any time before a court-ordered sale, the member may extinguish the charging order by
satisfying the judgment and filing a certified notice of satisfaction with the court that issued
the charging order. -/
  | extinguishChargingOrder (suit : Suit c)
/- § 81-904
§ 81-904. Consent to jurisdiction; service of process. (a) By becoming a member or accepting
appointment as a member representative, a person irrevocably consents in connection with any
covered proceeding to: (1) Personal jurisdiction in any court located in this State for any
covered proceeding; and (2) The appointment of the AIC’s registered agent, or the Secretary of
State if the AIC does not have a registered agent, as an agent for service of process. (b) This
section applies whether or not the person continues to be a member or member representative when
the covered proceeding is commenced. -/
  | consentToDelawareJurisdiction (suit : Suit c)
/- § 8008(c)(1)
(c)(1) By entering into a transaction with the sandbox-authorized AIC involving an innovation
that is authorized under this chapter after having received the disclosure required under
subsection (a) of this section, the counterparty is deemed to have consented to personal
jurisdiction in this State for the purpose of a dispute arising out of or in connection with the
transaction, and is deemed to have agreed that the Court of Chancery is the exclusive forum for
the resolution of the dispute. (2) By entering into a transaction involving an innovation that is
authorized under this chapter, the sandbox- authorized AIC is deemed to have agreed that the
Court of Chancery is the exclusive forum for the resolution of a dispute arising out of or in
connection with the transaction. (3) The Court of Chancery has exclusive jurisdiction to hear and
determine a dispute arising out of or in connection with a transaction involving an innovation
that is authorized under this chapter. -/
  | consentToExclusiveTransactionForum (deal : Deal c)
/- § 8009(e)(1)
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
  | suspendOrRevokeAndOrderDissolution (act : Act c)
/- § 8010(c)
(c) A sandbox participant is subject to the requirements of Chapter 12B of this title and shall
promptly notify the Sandbox Administrator and the Consumer Protection Unit of the Department of
Justice of a breach of security, as defined in § 12B-101 of this title. -/
  | notifyAdministratorOfBreachPromptly (incident : Incident c)
/- § 8010(c)
(c) A sandbox participant is subject to the requirements of Chapter 12B of this title and shall
promptly notify the Sandbox Administrator and the Consumer Protection Unit of the Department of
Justice of a breach of security, as defined in § 12B-101 of this title. -/
  | notifyConsumerProtectionUnitOfBreachPromptly (incident : Incident c)
/- § 8010(a)
(a) A sandbox participant shall retain all records received, maintained, or produced by the
sandbox participant or the sandbox-authorized AIC in the ordinary course of business regarding an
innovation tested in the regulatory sandbox for a minimum of 2 years after the conclusion of the
sandbox participant’s participation in the regulatory sandbox. -/
  | retainForTwoYearsAfterParticipation (record : FileRecord c)
/- 29 Del. C. § 10003(a)
(a) All public records shall be open to inspection and copying during regular business hours by
the custodian of the records for the appropriate public body. Reasonable access to and reasonable
facilities for copying of these records shall not be denied to any citizen. -/
  | inspectOrCopyDuringRegularBusinessHours (record : FileRecord c)
/- § 8012(b)
(b) The Sandbox Administrator may seek records from a sandbox participant. On the Sandbox
Administrator’s request, a sandbox participant must promptly make the requested record available
for inspection by the Sandbox Administrator. -/
  | promptlyMakeAvailableForInspection (record : FileRecord c)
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
  | forwardServiceToCompanyAndRepresentative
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
  | forwardAnnualTaxStatement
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
  | provideCurrentContactInformation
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
  | verifyContactsUnderSecretaryRules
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
  | retainAccessibleContacts
/- § 81-117(b); § 81-802(h)
(b) On delivery of any filing, the Secretary of State shall record the date and time of the
delivery of the filing. Unless the Secretary of State finds that any filing does not conform to
law of this State or any guidelines, rules, or regulations, on receipt of all filing fees
required by law or regulation, the Secretary of State must: (1) File and index the filing; (2)
Certify that the filing has been filed and the effective date and time of the filing; (3) Prepare
and return to the filer a certified copy of the filing; and (4) Enter information from the filing
into the Delaware Corporation Information System, or any successor system, and maintain the
information as a public record on a suitable medium.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | fileAndIndex (filing : Filing c)
/- § 81-117(b); § 81-802(h)
(b) On delivery of any filing, the Secretary of State shall record the date and time of the
delivery of the filing. Unless the Secretary of State finds that any filing does not conform to
law of this State or any guidelines, rules, or regulations, on receipt of all filing fees
required by law or regulation, the Secretary of State must: (1) File and index the filing; (2)
Certify that the filing has been filed and the effective date and time of the filing; (3) Prepare
and return to the filer a certified copy of the filing; and (4) Enter information from the filing
into the Delaware Corporation Information System, or any successor system, and maintain the
information as a public record on a suitable medium.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | certifyFilingAndEffectiveTime (filing : Filing c)
/- § 81-117(b); § 81-802(h)
(b) On delivery of any filing, the Secretary of State shall record the date and time of the
delivery of the filing. Unless the Secretary of State finds that any filing does not conform to
law of this State or any guidelines, rules, or regulations, on receipt of all filing fees
required by law or regulation, the Secretary of State must: (1) File and index the filing; (2)
Certify that the filing has been filed and the effective date and time of the filing; (3) Prepare
and return to the filer a certified copy of the filing; and (4) Enter information from the filing
into the Delaware Corporation Information System, or any successor system, and maintain the
information as a public record on a suitable medium.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | returnCertifiedCopy (filing : Filing c)
/- § 81-117(b); § 81-802(h)
(b) On delivery of any filing, the Secretary of State shall record the date and time of the
delivery of the filing. Unless the Secretary of State finds that any filing does not conform to
law of this State or any guidelines, rules, or regulations, on receipt of all filing fees
required by law or regulation, the Secretary of State must: (1) File and index the filing; (2)
Certify that the filing has been filed and the effective date and time of the filing; (3) Prepare
and return to the filer a certified copy of the filing; and (4) Enter information from the filing
into the Delaware Corporation Information System, or any successor system, and maintain the
information as a public record on a suitable medium.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | enterAndMaintainPublicFilingRecord (filing : Filing c)
/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
  | marshalAssets
/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
  | dischargeDebtsObligationsAndLiabilities
/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
  | settleAndCloseActivities
/- § 81-602(a),(c)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(c) To wind up the AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2)
Discharge the AIC’s debts, obligations, and other liabilities; (3) Settle and close the AIC’s
activities and affairs; and (4) Distribute any remaining assets to the member. -/
  | distributeRemainingAssetsToMember
/- § 81-606(a)
(a) In winding up, the dissolved AIC must apply the AIC’s assets to discharge the AIC’s
obligations to creditors in order of priority, including any obligations to the member in the
member’s capacity as a creditor. -/
  | payCreditorsInPriorityIncludingMemberCreditors
/- § 81-607(a)
(a) After the dissolved AIC has finished winding up the AIC’s affairs, the member, legal
representative, or receiver designated to wind up the activities and affairs must file a
certificate of cancellation with the Secretary of State. -/
  | fileCertificateOfCancellation
/- § 81-704(a)
(a) An AIC must indemnify a person against amounts incurred by reason of the person’s former or
present capacity as a member in connection with any action, suit, or proceeding, if the claim,
demand, debt, obligation, or other liability does not arise from the person’s breach of §§ 81-405
or 81-407 of this title. -/
  | indemnifyForMembershipExpenses (suit : Suit c)
/- § 81-803(a)
(a) If an AIC has not paid an annual tax for 3 years, then the Secretary of State must cancel its
certificate of formation. -/
  | cancelFormationCertificateForThreeUnpaidYears (year : Nat)
/- § 81-802(h)
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | acceptCompanyCertificate (filing : Filing c)
/- § 81-801(1)
§ 81-801. Tax treatment. For purposes of any tax imposed by this State or any instrumentality,
agency, or political subdivision of this State: (1) An AIC is classified as a partnership; and
(2) The member is classified as a resident or nonresident partner using the same status as the
member has for federal income tax purposes. -/
  | partnershipForStateTax
/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
  | reviewCompletenessWithinTenBusinessDays (o : Org) (app : Application c o)
/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
  | consultEachApplicableAgencyWithinTenBusinessDays (o : Org) (app : Application c o)
/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
  | makeRecommendationWithinTenBusinessDays (o : Org) (app : Application c o)
/- § 8006(b)
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
  | approveOrDenyByDecisionDeadline (o : Org) (app : Application c o)
/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
  | authorizeFormation (o : Org) (app : Application c o)
/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
  | issueRegistrationNumber (o : Org) (app : Application c o)
/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
  | formAIC
/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
  | completeTestWithin24Months
/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
  | complyWithAllNonexemptLaws
/- § 8007(b)
(b) An innovation tested within the regulatory sandbox may only be tested with a counterparty. -/
  | testWithCounterparty (deal : Deal c)
/- § 8009(a)
(a) of this section, the sandbox participant’s regulatory sandbox period terminates at the end of
the sandbox participant’s regulatory sandbox period and the sandbox participant must immediately
cease offering an innovation. -/
  | giveNoticeAtLeast30DaysBeforeEnd
/- § 8009(b)
(b) If the Sandbox Administrator does not receive the notification from the sandbox participant
under subsection -/
  | immediatelyCeaseOffering
/- § 8009(c)
(c) If a sandbox participant’s test includes offering an innovation that requires ongoing duties,
the sandbox participant must continue to fulfill those duties or arrange for another person to
fulfill those duties after the date the sandbox participant’s regulatory sandbox period ends. -/
  | continueOrArrangePerformanceAfterEnd
/- § 8009(d)
(d) A sandbox participant may voluntarily end the sandbox participant’s participation in the
regulatory sandbox, consistent with the sandbox participant’s plan submitted as part of the
application process under § 8005 of this title and subject to any additional requirements imposed
by the Sandbox Committee. The sandbox participant shall notify the Sandbox Administrator
immediately following the sandbox participant’s decision to voluntarily end the sandbox
participant’s participation in the regulatory sandbox. -/
  | notifyImmediatelyOfVoluntaryEnd
/- § 8009(e)(2)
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
  | appealAdministrativeSuspension
/- § 8010(b)
(b) If an innovation fails before the end of the sandbox participant’s regulatory sandbox period,
the sandbox participant must notify the Sandbox Administrator and report on actions taken to
ensure a counterparty has not been harmed as a result of the innovation’s failure. -/
  | reportFailureAndProtectiveAction
/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
  | overseeAndEnforceSandbox
/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
  | recommendUpdatesForConsistencyWithFederalAndStateLaw
/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
  | performOtherActionsRequiredByChapter
/- § 8004(a)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
  | adoptImplementingRules
/- § 8004(a)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
  | adoptEmergencyImplementingRules
/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
  | establishApplicationFee
/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
  | depositFeesInSecretaryTransferAccount
/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
  | publishApplicationForm
/- § 8012
§ 8012. Sandbox participant’s reporting requirements; monitoring; agreements. (a) The Sandbox
Committee may, by rule, establish requirements related to periodic reports from a sandbox
participant on the sandbox participant’s test. (b) The Sandbox Administrator may seek records
from a sandbox participant. On the Sandbox Administrator’s request, a sandbox participant must
promptly make the requested record available for inspection by the Sandbox Administrator. (c) The
Sandbox Committee may enter into agreements with state, federal or foreign regulators in
advancing the purpose of regulatory sandbox, which may include allowing sandbox participants to
operate in other jurisdictions and allowing entities authorized to operate in other jurisdictions
to be recognized as sandbox participants in this State. -/
  | setPeriodicReportRequirementsByRule
/- § 8012
§ 8012. Sandbox participant’s reporting requirements; monitoring; agreements. (a) The Sandbox
Committee may, by rule, establish requirements related to periodic reports from a sandbox
participant on the sandbox participant’s test. (b) The Sandbox Administrator may seek records
from a sandbox participant. On the Sandbox Administrator’s request, a sandbox participant must
promptly make the requested record available for inspection by the Sandbox Administrator. (c) The
Sandbox Committee may enter into agreements with state, federal or foreign regulators in
advancing the purpose of regulatory sandbox, which may include allowing sandbox participants to
operate in other jurisdictions and allowing entities authorized to operate in other jurisdictions
to be recognized as sandbox participants in this State. -/
  | enterRegulatoryCooperationAgreements
/- § 8013
§ 8013. Sandbox Committee reports. (a) The Sandbox Committee may publish interim reports
including any of the following information: (1) The number of eligible sandbox applicants that
applied to participate in the regulatory sandbox. (2) General categories of innovations being
tested in the regulatory sandbox. (3) Results from the tests performed in the regulatory sandbox.
(4) Any other information the Sandbox Committee deems relevant. (b) Not later than 6 months after
the conclusion of the final regulatory sandbox period, the Sandbox Committee shall prepare and
publish a final report on the Sandbox Committee’s findings and recommendations related to the
Artificial Intelligence Regulatory Sandbox Program under this chapter. (c) The Sandbox Committee
shall submit a report prepared under subsection (a) or (b) of this section to all of the
following: (1) The President Pro Tempore and Secretary of the Senate, for distribution to all
Senators. (2) The Speaker and Chief Clerk of the House of Representatives, for distribution to
all Representatives. (3) The Director and Librarian of the Division of Legislative Services. (4)
The Director of the Delaware Public Archives. (5) The Governor. -/
  | publishInterimReport
/- § 8013
§ 8013. Sandbox Committee reports. (a) The Sandbox Committee may publish interim reports
including any of the following information: (1) The number of eligible sandbox applicants that
applied to participate in the regulatory sandbox. (2) General categories of innovations being
tested in the regulatory sandbox. (3) Results from the tests performed in the regulatory sandbox.
(4) Any other information the Sandbox Committee deems relevant. (b) Not later than 6 months after
the conclusion of the final regulatory sandbox period, the Sandbox Committee shall prepare and
publish a final report on the Sandbox Committee’s findings and recommendations related to the
Artificial Intelligence Regulatory Sandbox Program under this chapter. (c) The Sandbox Committee
shall submit a report prepared under subsection (a) or (b) of this section to all of the
following: (1) The President Pro Tempore and Secretary of the Senate, for distribution to all
Senators. (2) The Speaker and Chief Clerk of the House of Representatives, for distribution to
all Representatives. (3) The Director and Librarian of the Division of Legislative Services. (4)
The Director of the Delaware Public Archives. (5) The Governor. -/
  | publishFinalReportWithinSixMonths
/- § 8013
§ 8013. Sandbox Committee reports. (a) The Sandbox Committee may publish interim reports
including any of the following information: (1) The number of eligible sandbox applicants that
applied to participate in the regulatory sandbox. (2) General categories of innovations being
tested in the regulatory sandbox. (3) Results from the tests performed in the regulatory sandbox.
(4) Any other information the Sandbox Committee deems relevant. (b) Not later than 6 months after
the conclusion of the final regulatory sandbox period, the Sandbox Committee shall prepare and
publish a final report on the Sandbox Committee’s findings and recommendations related to the
Artificial Intelligence Regulatory Sandbox Program under this chapter. (c) The Sandbox Committee
shall submit a report prepared under subsection (a) or (b) of this section to all of the
following: (1) The President Pro Tempore and Secretary of the Senate, for distribution to all
Senators. (2) The Speaker and Chief Clerk of the House of Representatives, for distribution to
all Representatives. (3) The Director and Librarian of the Division of Legislative Services. (4)
The Director of the Delaware Public Archives. (5) The Governor. -/
  | sendReportToLegislativeOfficersArchivesAndGovernor
/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
  | issueComplianceGuidelines
/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
  | requirePrescribedForms
/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
  | requireCoverSheet
/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
  | establishAndChargeFilingFees
/- § 81-110(a)
(a) The Secretary of State may: (1) Issue guidelines, rules, or regulations to ensure compliance
with this chapter; (2) Require the use of the Secretary of State’s forms for any filing; (3)
Require a cover sheet for any filing; (4) Establish a schedule of fees for processing filings or
performing other services and charge those fees; and (5) Make a list of registered agents
available to the public. -/
  | publishRegisteredAgentList
/- § 81-110(c)
(c) The Secretary of State may refuse to make a filing if: (1) The filer has failed to comply
with this chapter; (2) The Secretary of State has prescribed the use of a form and the filing
does not follow the form; or (3) The Secretary of State has established a fee for the filing and
the filer has not paid the fee. -/
  | refuseFiling (filing : Filing c)
/- § 81-202(a),(b)
(a) The member may amend or restate the certificate of formation at any time to change the name,
registered office, name of the registered agent, or statement of purpose of the AIC. The member
must amend the certificate of formation to admit a new member under § 81-502 of this title.
(b) To amend the AIC’s certificate of formation, the AIC or the member must file a certificate of
amendment stating: (1) The name of the AIC; and (2) The text of the amendment. -/
  | amendCertificate (filing : Filing c)
/- § 81-202(d)
(d) If the AIC or the member knows that any information in a certificate of formation was
inaccurate when the certificate was filed or has become inaccurate, the member must promptly file
a certificate of correction or a certificate of amendment correcting the information. -/
  | promptlyFileCorrectingAmendmentOrCorrection (filing : Filing c)
/- § 81-204
§ 81-204. Powers. An AIC has the capacity to sue and be sued in the AIC’s own name and the power
to do all things necessary or convenient to carry on the AIC’s activities and affairs within the
AIC’s statement of purpose. -/
  | carryOnActivityWithinPurpose (act : Act c)
/- § 81-204
§ 81-204. Powers. An AIC has the capacity to sue and be sued in the AIC’s own name and the power
to do all things necessary or convenient to carry on the AIC’s activities and affairs within the
AIC’s statement of purpose. -/
  | sueOrBeSuedInOwnName (suit : Suit c)
/- § 81-206(a)
(a) The AIC, the AI agent, and the member are bound by the operating agreement, whether or not
the AIC, the AI agent, or the member has signed the operating agreement. -/
  | boundByOperatingAgreement
/- § 81-206(b)
(b) The AIC and the member may enforce the operating agreement, whether or not the AIC or the
member has signed the operating agreement. -/
  | enforceOperatingAgreement
/- § 81-301(a),(b)
(a) Except as provided in this chapter, the manager manages the business and affairs of the AIC
and conducts the business of the AIC. The manager is an agent of the AIC.
(b) The manager must manage the AIC in compliance with the operating agreement and this chapter. -/
  | manageInComplianceWithAgreementAndChapter
/- § 81-302(b)
(b) A member is not an agent of an AIC solely by reason of being a member. -/
  | membershipAloneConfersNoAgency
/- § 81-303(a)
(a) A debt, obligation, or other liability of an AIC is solely the debt, obligation, or other
liability of the AIC. The member is not personally liable, directly or indirectly, by way of
contribution or otherwise, for a debt, obligation, or other liability of the AIC solely by reason
of being or acting as a member. This subsection applies regardless of the dissolution of the AIC. -/
  | membershipAloneCreatesNoPersonalLiability
/- § 81-501
§ 81-501. Nature of member interest. The member interest is personal property. -/
  | interestIsPersonalProperty
/- § 81-901
§ 81-901. Reservation of power to amend or repeal. The General Assembly may amend or repeal all
or part of this chapter at any time with all AICs governed by the amendment or repeal. -/
  | amendOrRepealChapter (law : Provision)
/- 6 Del. C. § 12B-100
Any person who conducts business in this State and owns, licenses, or maintains personal
information shall implement and maintain reasonable procedures and practices to prevent the
unauthorized acquisition, use, modification, disclosure, or destruction of personal information
collected or maintained in the regular course of business. -/
  | maintainReasonableDataSecurity (incident : Incident c)
/- 6 Del. C. § 12B-102(b)
(b) A person that maintains computerized data that includes personal information that the person
does not own or license shall give notice to and cooperate with the owner or licensee of the
information of any breach of security immediately following determination of the breach of
security. For purposes of this subsection, “cooperation” includes sharing with the owner or
licensee information relevant to the breach. -/
  | immediatelyNotifyOwnerAndCooperate (incident : Incident c)
/- 6 Del. C. § 12B-102(a),(c)
(a) Any person who conducts business in this State and who owns or licenses computerized data
that includes personal information shall provide notice of any breach of security following
determination of the breach of security to any resident of this State whose personal information
was breached or is reasonably believed to have been breached, unless, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
  | notifyAffectedResidentWithoutUnreasonableDelay (incident : Incident c)
/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
  | designateNewAIManagerWithin30Days
/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
  | manageUntilNewManagerDesignated
/- § 81-111(e)
(e) A person that signs a filing affirms under penalty of perjury that the information in the
filing is accurate. -/
  | affirmAccuracyUnderPenaltyOfPerjury (filing : Filing c)
/- § 81-502(c)
(c) On becoming the member, the transferee becomes liable for all obligations of the transferor. -/
  | assumeTransferorObligations (act : Act c)
/- § 81-704(b)
(b) An AIC may advance reasonable expenses, including attorney’s fees, incurred by reason of a
person’s former or present capacity as a member, if the person promises to repay the AIC if the
person ultimately is determined not to be entitled to indemnification. -/
  | advanceReasonableExpenses (suit : Suit c)
/- § 8002(h)
(h)(1) Except as provided under paragraph (h)(2) of this section, a member of the Sandbox
Committee, or individual attending a meeting of the Sandbox Committee as a designee of a member,
shall maintain the confidentiality of a record provided to or obtained by the Sandbox Committee
under this chapter. (2) An individual attending a meeting of the Sandbox Committee as a designee
of a member may share a record or the contents of a record with the member who designated the
individual. -/
  | keepCommitteeRecordConfidential (record : FileRecord c)
/- § 8011(b)
(b) The Sandbox Administrator or Sandbox Committee may disclose a record of an eligible sandbox
applicant or sandbox participant that is submitted or obtained under this chapter to any of the
following: (1) An applicable agency or another agency of this State. (2) A federal agency. (3) A
representative of a foreign country that has regulatory or supervisory authority over the
activities of the eligible sandbox applicant or sandbox participant. (4) A federal, state, or
county grand jury in response to a lawful subpoena. (5) The State Auditor or Inspector General,
as applicable, for the purpose of conducting an audit or other review authorized by other law of
this State. -/
  | discloseToAuthorizedRecipient (record : FileRecord c)
/- § 81-110(b)
(b) The Secretary of State must maintain for at least 5 years a record reflecting each service of
process on the Secretary of State under this chapter, which must include the names of the
plaintiff and defendant, caption, case number, and nature of the proceeding and the day and time
when the service was made and the return date. -/
  | maintainProcessRecordWithPartiesCaptionNumberNatureAndDates (suit : Suit c)
/- § 81-904(a)(2)
(a) By becoming a member or accepting appointment as a member representative, a person
irrevocably consents in connection with any covered proceeding to: (1) Personal jurisdiction in
any court located in this State for any covered proceeding; and (2) The appointment of the AIC’s
registered agent, or the Secretary of State if the AIC does not have a registered agent, as an
agent for service of process. -/
  | appointSecretaryForService (suit : Suit c)
/- § 81-303(d)
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
  | answerPersonallyForCompanyMisuse (act : Act c)
/- § 81-303(c)
(c) The member is not liable for any act or omission that the AIC takes or fails to take, or that
another person takes or fails to take at the direction of the AIC, solely on the basis that the
AIC was an instrumentality of the member or under principles of agency law if the AIC at the time
of the alleged action or omission was adequately capitalized. -/
  | shieldAgainstSoleInstrumentalityOrAgencyTheory (suit : Suit c)
/- §§ 81-406(b), 81-407(a)
(b) The AI agent or the member may determine to make the distribution.
(a) Notwithstanding § 81-406 of this title, an AIC may not make a distribution before dissolution
if the AIC would not be adequately capitalized after the distribution. -/
  | determineToMakeDistribution (act : Act c)
/- § 81-407(c)
(c) An AIC’s indebtedness to a member for a distribution is subordinate to the AIC’s general,
unsecured creditors. -/
  | distributionDebtRanksBelowGeneralUnsecuredDebt (act : Act c)
/- § 81-108(d)
(d) A registered agent may change the registered office of an AIC the registered agent represents
by filing a certificate, signed by the registered agent, identifying the previous registered
office and the new registered office. -/
  | changeRegisteredOffice (filing : Filing c)
/- § 81-108(e)
(e) If the registered agent changes the registered agent’s name, the registered agent must file a
certificate identifying the previous name, the new name, and the registered office. -/
  | fileCertificateGivingOldNewNameAndOffice (filing : Filing c)
/- § 81-108(c)
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change. -/
  | reportChangeOfRequiredInformation (filing : Filing c)
/- § 81-110(f)
(f) If the Court of Chancery enters an order barring a person from acting as a registered agent,
the Secretary of State must give notice to each AIC and each member representative using their
last known contact information. -/
  | notifyEachCompanyAndMemberRepresentativeAtLastKnownContact (suit : Suit c)
/- § 81-205(c)
(c) The operating agreement must summarize the structure, abilities, and training of the AI
agent. The member may change the structure, abilities, and training of the AI agent without
amending the operating agreement unless the summary in the operating agreement would be
incorrect. -/
  | changeStructureAbilitiesOrTrainingWithoutAmendment
/- § 81-206(c)
(c) A person intending to become the member may agree to a preformation agreement establishing
terms that will become the operating agreement when the AIC is formed. -/
  | preformationTermsBecomeOperatingAgreement
/- § 81-503(c)
(c) If necessary to collect distributions, the court may: (1) Appoint a receiver with the power
to obtain information relevant to the availability of distributions; and (2) Make all other
orders necessary to give effect to the charging order. -/
  | appointReceiverAndOrderMeasuresToCollect (suit : Suit c)
/- § 81-503(f)
(f) This section provides the exclusive remedy for a judgment creditor to enforce a judgment
against a member from the member’s interest. -/
  | chargingOrderExclusiveForCollectionFromInterest (suit : Suit c)
/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
  | prosecuteOrDefendCivilCriminalOrAdministrativeActions (act : Act c)
/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
  | transferPropertyDuringWindingUp (act : Act c)
/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
  | settleDisputesDuringWindingUp (act : Act c)
/- § 81-602(d)(1)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
  | operateTemporarilyToMaximizeAssets (act : Act c)
/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
  | recoverFromUndistributedAssets (claim : Claim c)
/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
  | recoverFromPostDissolutionDistributions (claim : Claim c)
/- § 81-605(a),(b)
(a) During winding up, a dissolved AIC that has published a notice under § 81-604 of this title
may file an application with Court of Chancery for a determination of the amount and form of
security to be provided for payment of claims that are reasonably expected to arise after the
date of dissolution based on facts known to the AIC and at the time of application: (1) Are
contingent; (2) Have not been made known to the AIC; or (3) Are based on an event occurring after
the date of dissolution.
(b) Security is not required for any claim that is or is reasonably anticipated to be barred
under § 81-604 of this title. -/
  | applyForCourtDeterminationOfSecurity (claim : Claim c)
/- § 81-605(c)
(c) Not later than 10 days after the filing of an application under subsection (a) of this
section, the dissolved AIC must give notice of the proceeding to each claimant holding a
contingent claim known to the AIC. -/
  | giveNoticeOfSecurityProceeding (suit : Suit c)
/- § 81-605(d)
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. -/
  | appointGuardianForUnidentifiedClaimants (suit : Suit c)
/- § 81-605(d)
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. -/
  | payReasonableGuardianAndExpertWitnessExpenses (suit : Suit c)
/- § 81-705(c)
(c) An AIC may charge a former member the reasonable costs of providing the information, limited
to the costs of labor and material. -/
  | chargeReasonableLaborAndMaterialCosts (record : FileRecord c)
/- § 81-705(f)
(f) A former member may sue to enforce the former member’s right to information in the Court of
Chancery. The Court of Chancery may summarily order the AIC to provide information. The Court of
Chancery may impose limitations or conditions on access to the information. -/
  | sueToEnforceRightToInformation (record : FileRecord c)
/- § 81-802(a),(b)
(a) Every AIC must pay an annual tax, for the use of this State, in the amount of $1,000.
(b) The annual tax is due and payable on June 1 in the calendar year following the year of
formation and annually on June 1 thereafter. -/
  | payAnnualTaxForState (year : Nat)
/- § 81-802(d)
(d) If the AIC fails to pay the annual tax on or before June 1 in any year, the Secretary of
State may assess a penalty on any late payment and may assess interest on any unpaid amounts at a
rate prescribed in any guidelines, rules, or regulations the Secretary of State establishes. -/
  | assessLateTaxPenalty (year : Nat)
/- § 81-802(d)
(d) If the AIC fails to pay the annual tax on or before June 1 in any year, the Secretary of
State may assess a penalty on any late payment and may assess interest on any unpaid amounts at a
rate prescribed in any guidelines, rules, or regulations the Secretary of State establishes. -/
  | assessPrescribedInterestOnUnpaidAmounts (year : Nat)
/- § 81-802(f)
(f) The annual tax is a debt of the AIC with first priority in the event of insolvency. -/
  | taxDebtHasFirstPriorityInInsolvency (year : Nat)
/- § 81-802(g)(2)
(g) If any annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1)
The AIC ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary
of State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid. -/
  | applyToBarBusinessUntilPayment (suit : Suit c)
/- § 81-802(i)
(i) The failure to pay an annual tax does not impair any contract, deed, mortgage, security
interest, lien, or act of the AIC or prevent the AIC from defending any action, suit, or
proceeding with any court of this State. -/
  | defendDespiteTaxArrears (suit : Suit c)
/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
  | maintainListOfCancelledCompanies (year : Nat)
/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
  | publishListOnlineForOneWeekByOctober31 (year : Nat)
/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
  | advertiseAddressInDelawareNewspaperOfGeneralCirculation (year : Nat)
/- § 8008(a) “Before interacting with a counterparty, a sandbox-authorized AIC shall disclose
all of the following to the counterparty”. -/
  | discloseBeforeInteraction (deal : Deal c)
/- § 8008(b) “The Sandbox Committee shall notify the sandbox participant of the additional
disclosures required under this subsection”. -/
  | notifyOfAdditionalDisclosures (deal : Deal c)
  | makeAdditionalDisclosures (deal : Deal c)
/- § 8008(c)(3) “The Court of Chancery has exclusive jurisdiction to hear and determine a dispute
arising out of or in connection with a transaction involving an innovation that is authorized
under this chapter”. -/
  | hearTransactionDisputeExclusively (deal : Deal c) (suit : Suit c)
/- § 81-704(c) “An AIC may purchase and maintain insurance to protect the AIC or any person
against liability related to the person’s capacity as a member”. -/
  | purchaseOrMaintainInsurance (policy : Act c) (member : Person)
  deriving Repr

structure LegalAction where
  company : Company
  actor : Party
  toward : Party
  performance : Performance company
  deriving Repr

/- § 81-201(b),(c)
(b) A certificate of formation must state: (1) The name of the AIC; (2) The name of the member of
the AIC; (3) The address of the AIC’s registered office; (4) The name and address of the AIC’s
registered agent; (5) A statement that the business and affairs of the AIC are managed, and the
business of the AIC is conducted, by an artificial intelligence agent; and (6) The statement of
purpose.
(c) A certificate of formation may not include other information. -/
inductive ManagementStatement | managedAndConductedByArtificialIntelligenceAgent
  deriving Repr, DecidableEq

structure Address where
  mailing : String
  deriving Repr, DecidableEq

structure PurposeStatement where
  nature : String
  purpose : String
  scope : String
  deriving Repr, DecidableEq

structure FormationText (c : Company) (founder : Org) where
  companyName : String
  memberName : String
  registeredOffice : Address
  registeredAgent : Org
  agentName : String
  agentAddress : Address
  management : ManagementStatement
  statementOfPurpose : PurposeStatement
  deriving Repr, DecidableEq

/- § 81-201(a)–(e)
(a) A person that will serve as the initial member of an AIC may form the AIC by filing a
certificate of formation. An AIC may not be the member of an AIC.
(b) A certificate of formation must state: (1) The name of the AIC; (2) The name of the member of
the AIC; (3) The address of the AIC’s registered office; (4) The name and address of the AIC’s
registered agent; (5) A statement that the business and affairs of the AIC are managed, and the
business of the AIC is conducted, by an artificial intelligence agent; and (6) The statement of
purpose.
(c) A certificate of formation may not include other information.
(d) An AIC is formed when the certificate of formation becomes effective.
(e) The member identified in the original certificate of formation becomes the member when the
certificate of formation becomes effective. A person that becomes the member under § 81-502 of
this title becomes the member when the amendment to the certificate of formation required by §
81-202 of this title becomes effective. -/
structure Formation (c : Company) where
  founder : Org
  application : Application c founder
  certificate : Filing c
  record : FileRecord c
  text : FormationText c founder
  signer : Person
  deriving Repr, DecidableEq

/- § 81-401; § 81-502
§ 81-401. Membership. (a) An AIC may have only 1 member. (b) A person becomes a member: (1) On
filing of the certificate of formation identifying the person as the initial member; or (2) As
provided in §§ 81-502 or 81-503(d) of this title. (c) A person automatically ceases to be a
member if: (1) In the case of an individual: a. The individual dies; b. A guardian or conservator
is appointed for the individual; or c. A court determines that the individual cannot perform the
duties of a member; (2) In the case of an entity: a. The entity is dissolved; or b. The entity
ceases to meet the criteria for serving as a member; (3) The person becomes a debtor in
bankruptcy; (4) The person signs an assignment for the benefit of creditors; or (5) The person
seeks, consents to, or acquiesces in the appointment of a trustee or receiver.
§ 81-502. Transfer of member interest. (a) A member may not transfer a member interest unless:
(1) The member transfers 100% of a member interest to a person that can serve as a member; (2)
The operating agreement is amended or restated to provide for the admission of the transferee as
a member; and (3) The certificate of formation is amended to state the name of the transferee
member. (b) A transfer of a member interest cannot become effective before the effectiveness of
the filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of
this section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. (c) On becoming the member, the transferee becomes liable for all
obligations of the transferor. (d) Any non-compliant transfer is void. -/
/- § 8001(6),(8)
(6) “Counterparty” means an entity that enters into transactions with a sandbox-authorized AIC
that is being tested by a sandbox participant.
(8)a. “Entity” means a corporation, business trust, statutory trust, estate, trust, partnership,
limited liability company, association, joint venture, government or governmental subdivision,
agency, or instrumentality, or any other legal or commercial entity. b. “Entity” includes a
protected, registered, or other series, however denominated, of a legal or commercial entity
under paragraph (8)a. of this section if the series is established under law that limits, or
limits if conditions specified under law are satisfied, the ability of a creditor of the legal or
commercial entity under paragraph (8)a. of this section or of any other series of the legal or
commercial entity under paragraph (8)a. of this section to satisfy a claim from assets of the
series. c. “Entity” does not include an individual. -/
inductive EntityRef
  | organization (o : Org)
  | company (c : Company) (certificate : Formation c)
  deriving Repr, DecidableEq
def EntityRef.person : EntityRef → Person
  | .organization o => .organization o
  | .company c _ => .company c
instance : Coe Org EntityRef := ⟨.organization⟩

inductive Change (c : Company)
  | transfer (when_ : Moment) (seller buyer : Person) (instrument : Conveyance c seller buyer)
  | cessation (when_ : Moment) (holder : Person)
  deriving Repr, DecidableEq
def Change.time {c} : Change c → Moment
  | .transfer t .. | .cessation t .. => t
structure Register (c : Company) where
  formation : Formation c
  changes : List (Change c)
  corrections : List (Filing c × Filing c) := []
  deriving Repr, DecidableEq

/- § 81-205(a)–(d)
(a) Except as provided in subsections (c) and (d) of this section, the operating agreement
governs: (1) Relations between the member and the AIC; (2) The rights and duties of the member;
and (3) The means and conditions for amending the operating agreement.
(b) If the operating agreement does not address a matter, this chapter governs the matter.
(c) The operating agreement must summarize the structure, abilities, and training of the AI
agent. The member may change the structure, abilities, and training of the AI agent without
amending the operating agreement unless the summary in the operating agreement would be
incorrect.
(d) An operating agreement may not: (1) Authorize the AIC to have more than 1 member; (2) Vary
the statement of purpose; (3) Vary the governing law applicable under § 81-104 of this title; (4)
Vary any requirement, procedure, or provision of § 81-301 of this title; (5) Vary an AIC’s
capacity under § 81-204 of this title to sue and be sued in the AIC’s own name; (6) Vary any
requirement, procedure, or other provision of this chapter pertaining to: a. Registered agents;
b. The Secretary of State; or c. The Court of Chancery; (7) Relieve a person from liability for
conduct involving bad faith, willful or intentional misconduct, or willful violation of law; (8)
Vary the grounds for dissolution specified in §§ 81-601(a)(3) or (a)(4) of this title; (9) Vary
the requirement to wind up the AIC’s activities and affairs as specified in § 81-602 of this
title; (10) Restrict the right of the member to maintain an action under §§ 81-702 or 81-703 of
this title; or (11) Restrict the rights under this chapter of a person other than a member or
manager. -/
inductive AgreementMatter
  | memberRelations | memberRightsAndDuties | amendmentProcedure
  | multipleMembers | purpose | governingLaw | management | capacityToSue
  | registeredAgents | secretary | chancery | badFaithOrWillfulExculpation
  | statutoryDissolutionGrounds | mandatoryWindingUp | memberActions | outsidersRights
  deriving Repr, DecidableEq

/- § 81-802(a),(b)
(a) Every AIC must pay an annual tax, for the use of this State, in the amount of $1,000.
(b) The annual tax is due and payable on June 1 in the calendar year following the year of
formation and annually on June 1 thereafter. -/
structure TaxPeriod (c : Company) where
  formation : Formation c
  firstYear : Nat
  asOfYear : Nat
  deriving Repr

/- § 8002(a)(1)(a)–(d)
(a) The Sandbox Committee is established, which consists of all of the following: (1) The
following members, or a designee appointed by a member serving by virtue of position, who are
voting members of the Sandbox Committee: a. The Secretary of State. b. The Attorney General. c.
The Chief Justice of the Supreme Court. d. The Chair of the AI Commission. e. Two individuals who
are licensed to practice law in this State, appointed by the Governor. f. Two individuals with
experience in developing or implementing AI, appointed by the Governor. g. Two individuals,
appointed by the Secretary of State. (2) The following members, who are non-voting members of the
Sandbox Committee: a. A member of the House of Representatives from the majority caucus,
appointed by the Speaker of the House of Representatives. b. A member of the House of
Representatives from the minority caucus, appointed by the Speaker of the House of
Representatives. c. A member of the Senate from the majority caucus, appointed by the President
Pro Tempore of the Senate. d. A member of the Senate from the minority caucus, appointed by the
President Pro Tempore of the Senate.
(b) The Secretary of State is the Chair of the Sandbox Committee.
(c) The members appointed by the Governor or the Secretary of State serve at the pleasure of the
Governor or Secretary of State, as applicable.
(d) A member serving by virtue of position who is granted the ability to designate another
individual to attend a Sandbox Committee meeting on behalf of the member must provide the
designation in writing to the Chair. An individual attending a meeting on behalf of a member
serving by virtue of position has the same duties and rights as the member serving by virtue of
position. -/
inductive ExOfficio | secretary | attorneyGeneral | chiefJustice | commissionChair
  deriving Repr, DecidableEq
structure Meeting where
  serial : Nat
  deriving Repr, DecidableEq

/- § 81-102(7)
(7) “Covered proceeding” means a civil or administrative action, suit, or proceeding arising out
of or related to the business of the AIC or where the member or member representative is a
necessary party. -/
private def shortName (s : String) := (s.splitOn ".").getLastD s
instance {k : Kind} : SubjectLabel (Id k) :=
  ⟨fun id => shortName (reprStr k) ++ "#" ++ toString id.serial⟩
instance {c : Company} {k : EventKind} : SubjectLabel (Event k c) :=
  ⟨fun e => shortName (reprStr k) ++ "#" ++ toString e.serial ++ " of " ++ display c⟩
instance : SubjectLabel Person := ⟨fun
  | .individual h => display h | .organization o => display o
  | .agent a => display a | .company c => display c⟩
instance {c o} : SubjectLabel (Application c o) :=
  ⟨fun a => "application#" ++ toString a.serial ++ " of " ++ display o ++ " at " ++ display a.decisionSession⟩
instance {c} : SubjectLabel (Formation c) := ⟨fun f => "formation " ++ display f.certificate ++ " by " ++ display f.founder⟩
instance {c} : SubjectLabel (Register c) := ⟨fun r => display r.formation ++ ", changes " ++ toString r.changes.length⟩
instance {c p q} : SubjectLabel (Conveyance c p q) := ⟨fun x => display x.instrument ++ " from " ++ display p ++ " to " ++ display q⟩
instance {c} : SubjectLabel (Valuation c) := ⟨fun
  | .current => "current valuation" | .atAct a => "at " ++ display a
  | .afterDistribution a => "after distribution " ++ display a
  | .afterContribution a => "after contribution " ++ display a⟩
instance : SubjectLabel Issuer := ⟨fun
  | .witness => "world evidence" | .secretary => "Secretary of State"
  | .administrator => "Sandbox Administrator" | .committee => "Sandbox Committee"
  | .chancery => "Court of Chancery" | .court _ s => "court in " ++ display s
  | .company c => "judgment of " ++ display c | .agency a => display a
  | .federal cite | .otherLaw cite => cite⟩

end Delaware
