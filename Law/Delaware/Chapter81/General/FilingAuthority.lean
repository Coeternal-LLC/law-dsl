import Law.Delaware.Chapter81.Formation.Amendments
import Law.Delaware.Chapter81.General.RegisteredAgents
import Law.Delaware.Chapter81.Taxation.Assessment
import Law.Delaware.Chapter81.WindingUp.Administration

namespace Delaware
open Legislation

/- § 81-111(a) “The person that will become the initial member must sign the
initial certificate of formation.” Subsection (b) requires the member to sign
other filings except as otherwise provided. Under (d) an agent may sign on
behalf of the person that must sign, and the filing must affirm that authority. -/
inductive SigningCapacity (c : Company)
  | originalMember (formation : Formation c)
  | servingMember (register : Register c)
  | registeredAgent (agent : Org)
  | windingUp (register : Register c) (lastMember petitioner : Person) (suit : Suit c)
  deriving Repr

/- § 81-115(b)(1) “Be signed by the person permitted or required to sign the
filing being terminated”. The original instrument fixes the role. The person
signing a termination must establish that role or an agency from its holder. -/
def principalForOriginal (c : Company) (original : Filing c) (principal : Person)
    (capacity : SigningCapacity c) : Condition :=
  under "§§ 81-111, 81-115(b)(1)" define "person competent to sign the original filing" as
    match capacity with
    | .originalMember f => .literal (original == f.certificate && principal == .organization f.founder)
    | .servingMember r =>
      .literal (original != r.formation.certificate) AND
      fact (.signingDocument c original .ordinaryMemberInstrument) AND member c r principal
    | .registeredAgent agent =>
      .literal (principal == .organization agent) AND
      fact (.signingDocument c original .agentOfficeNameOrResignationInstrument) AND servingAgent c agent
    | .windingUp r m petitioner s =>
      fact (.signingDocument c original .instrumentOfWindingUp) AND
      dissolution c r m petitioner s AND withoutMember c r AND
      fact (.windingRole c principal s .designatedToWindUp) AND
      (fact (.windingRole c principal s .legalRepresentativeOfLastMember) OR
       (fact (.chanceryOrder c s .receiverForCause) AND fact (.windingRole c principal s .courtDesignatedReceiver)))

/- § 81-113(a)(1)
(a) Every filing must: (1) Be required or permitted by this chapter; (2) Be physically delivered
in written form, except to the extent the Secretary of State permits electronic delivery; (3) Be
written in English, with numbers in Arabic or Roman numerals; (4) Be signed; and (5) Identify the
name and capacity of the signer. -/
inductive FilingRoute (c : Company)
  | initial (formation : Formation c)
  | amendment (r : Register c) (m : Person)
  | admitBuyer (r : Register c) (seller buyer : Person) (x : Conveyance c seller buyer)
  | restatement (r : Register c) (m : Person)
  | correction (original : Filing c) (r : Register c)
  | termination (original : Filing c) (principal : Person) (capacity : SigningCapacity c)
  | agentOffice (agent : Org)
  | agentName (agent : Org)
  | agentSuccession (oldAgent successor : Org)
  | cancellation (r : Register c) (m petitioner filer : Person) (proceeding : Suit c)
  deriving Repr

/- § 81-113(a)(1)
(a) Every filing must: (1) Be required or permitted by this chapter; (2) Be physically delivered
in written form, except to the extent the Secretary of State permits electronic delivery; (3) Be
written in English, with numbers in Arabic or Roman numerals; (4) Be signed; and (5) Identify the
name and capacity of the signer. -/
def authorityToFile (c : Company) (f : Filing c) (signer : Person) (route : FilingRoute c) : Condition :=
  under "§ 81-113(a)(1)" define "filing required or permitted by the chapter" as
    match route with
    | .initial original =>
      .literal (decide (original.certificate = f) && decide (original.signer = signer)) AND
      fact (.priorFiling c f .noEarlierCompanyCertificateOnRegistry) AND permittedToForm c original
    | .amendment r m => (amendCertificate c r m f).condition AND .literal (signer == m)
    | .admitBuyer r seller buyer x =>
      .literal (decide (x.instrument = f) && signer == seller) AND
      member c r seller AND canServe buyer AND
      .equal (fact (.transferShare c seller buyer x .percentageOfEntireInterest)) (number 100) AND
      fact (.transferInstrument c seller buyer x .agreementAmendedOrRestatedAdmittingBuyer) AND
      fact (.transferInstrument c seller buyer x .certificateNamesBuyer)
    | .restatement r m => member c r m AND .literal (signer == m) AND
      fact (.amendment c f m .restatementIncludesAllPriorAmendments)
    | .correction original r =>
      member c r signer AND
      (fact (.correction c original f .inaccurateAtFiling) OR fact (.correction c original f .defectiveSignature)) AND
      fact (.correction c original f .identifiesOriginal) AND fact (.correction c original f .noFutureDate) AND
      (fact (.correction c original f .specifiesAndCorrectsDefect) OR fact (.correction c original f .statesNullAndVoid))
    | .termination original principal capacity =>
      principalForOriginal c original principal capacity AND
      (.literal (signer == principal) OR
       (fact (.authorityToSign c f principal signer .actingAsAgentOfPrincipal) AND
        fact (.authorityToSign c f principal signer .filingAffirmsAuthority))) AND
      fact (.terminationInstrument c original f signer .identifiesOriginal) AND .less .clock (filingEffectiveTime c original)
    | .agentOffice agent => servingAgent c agent AND .literal (signer == .organization agent) AND
      fact (.agentChanges c agent f .identifiesOldAndNewOffice) AND fact (.agentChanges c agent f .agentSigned)
    | .agentName agent => servingAgent c agent AND .literal (signer == .organization agent) AND
      fact (.agentChanges c agent f .changedName) AND fact (.agentChanges c agent f .identifiesOldNewNameAndOffice)
    | .agentSuccession previous successor =>
      servingAgent c previous AND qualifiedRegisteredAgent successor AND .literal (signer == .organization previous) AND
      fact (.agentReplacement c previous successor f .statesResignation) AND
      fact (.agentReplacement c previous successor f .statesSuccessorNameAndAddress) AND
      fact (.agentReplacement c previous successor f .attachesApprovingStatement)
    | .cancellation r m applicant filer s =>
      .literal (signer == filer) AND (cancelAfterWindingUp c r m applicant s filer).condition

/- §§ 81-113, 81-117(b), 81-802(h)
§ 81-113. Filing requirements. (a) Every filing must: (1) Be required or permitted by this
chapter; (2) Be physically delivered in written form, except to the extent the Secretary of State
permits electronic delivery; (3) Be written in English, with numbers in Arabic or Roman numerals;
(4) Be signed; and (5) Identify the name and capacity of the signer. (b) The filer must pay the
filing fee the Secretary of State requires, plus any fee, tax, interest, or penalty required by
law of this State or any guideline, rule, or regulation established by the Secretary of State.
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
def mustAcceptFiling (c : Company) (f : Filing c) (p : Person) (rec : FileRecord c) (route : FilingRoute c) (tax : TaxPeriod c) : Condition :=
  under "§§ 81-113, 81-117(b), 81-802(h)" define "Secretary must file a delivered, authorized, conforming instrument" as
    authorityToFile c f p route AND filingFormalities c f p rec AND
    NOT (fact (.filingReview c f .nonconformityFound)) AND
    (match route with | .initial _ => fact (.priorFiling c f .noEarlierCompanyCertificateOnRegistry)
                      | _ => inTaxGoodStanding c tax)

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
def fileAndIndex (c : Company) (f : Filing c) (p : Person) (rec : FileRecord c) (route : FilingRoute c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-117(b); § 81-802(h)" when
    actInForce AND (mustAcceptFiling c f p rec route tax)
  yields .must forAct ⟨c, .secretary, .person p, .fileAndIndex f⟩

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
def certifyFilingAndEffectiveTime (c : Company) (f : Filing c) (p : Person) (rec : FileRecord c) (route : FilingRoute c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-117(b); § 81-802(h)" when
    actInForce AND (mustAcceptFiling c f p rec route tax)
  yields .must forAct ⟨c, .secretary, .person p, .certifyFilingAndEffectiveTime f⟩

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
def returnCertifiedCopy (c : Company) (f : Filing c) (p : Person) (rec : FileRecord c) (route : FilingRoute c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-117(b); § 81-802(h)" when
    actInForce AND (mustAcceptFiling c f p rec route tax)
  yields .must forAct ⟨c, .secretary, .person p, .returnCertifiedCopy f⟩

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
def enterAndMaintainPublicFilingRecord (c : Company) (f : Filing c) (p : Person) (rec : FileRecord c) (route : FilingRoute c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-117(b); § 81-802(h)" when
    actInForce AND (mustAcceptFiling c f p rec route tax)
  yields .must forAct ⟨c, .secretary, .person p, .enterAndMaintainPublicFilingRecord f⟩

end Delaware
