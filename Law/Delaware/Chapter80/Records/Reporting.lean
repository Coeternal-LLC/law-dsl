import Law.Authorities.Delaware.DataBreach
import Law.Delaware.Chapter80.Records.Confidentiality
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 8010(c) “A sandbox participant is subject to the requirements of Chapter 12B of this
title and shall promptly notify ... of a breach of security, as defined in § 12B-101 of this
title”. Identify whose information system or processing relationship is involved. -/
def programBreach (c : Company) (r : Register c) (i : Incident c) (h : Human) : Condition :=
  under "§ 8010(c); 6 Del. C. § 12B-101(1)" define "breach of security in the participant’s test" as
    participant c r AND breachOfSecurity c i h AND
    (.literal (i.controller == .organization r.formation.founder || i.controller == .company c) OR
     fact (.processingRelationship c r.formation.founder r.formation.application i .custodianProcessedParticipantOrAICDataInThisTest))

/- § 8010(c)
(c) A sandbox participant is subject to the requirements of Chapter 12B of this title and shall
promptly notify the Sandbox Administrator and the Consumer Protection Unit of the Department of
Justice of a breach of security, as defined in § 12B-101 of this title. -/
def notifyAdministratorOfBreach (c : Company) (r : Register c) (i : Incident c) (h : Human) : Norm :=
  provision "§ 8010(c)" when
    actInForce AND programBreach c r i h
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .notifyAdministratorOfBreachPromptly i⟩

/- § 8010(c)
(c) A sandbox participant is subject to the requirements of Chapter 12B of this title and shall
promptly notify the Sandbox Administrator and the Consumer Protection Unit of the Department of
Justice of a breach of security, as defined in § 12B-101 of this title. -/
def notifyConsumerProtectionUnitOfBreach (c : Company) (r : Register c) (i : Incident c) (h : Human) : Norm :=
  provision "§ 8010(c)" when
    actInForce AND programBreach c r i h
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .consumerProtectionUnit, .notifyConsumerProtectionUnitOfBreachPromptly i⟩

/- § 8010(a)
(a) A sandbox participant shall retain all records received, maintained, or produced by the
sandbox participant or the sandbox-authorized AIC in the ordinary course of business regarding an
innovation tested in the regulatory sandbox for a minimum of 2 years after the conclusion of the
sandbox participant’s participation in the regulatory sandbox. -/
def recordRetention (c : Company) (r : Register c) (rec : FileRecord c) : Norm :=
  provision "§ 8010(a)" when
    actInForce AND (participant c r AND sandboxRecord c rec AND fact (.retention c rec .receivedMaintainedOrProducedInOrdinaryBusiness) AND
      fact (.retention c rec .concerningTestedInnovation))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .retainForTwoYearsAfterParticipation rec⟩

/- § 8012(b)
(b) The Sandbox Administrator may seek records from a sandbox participant. On the Sandbox
Administrator’s request, a sandbox participant must promptly make the requested record available
for inspection by the Sandbox Administrator. -/
def produceRequestedRecord (c : Company) (r : Register c) (rec : FileRecord c) : Norm :=
  provision "§ 8012(b)" when
    actInForce AND (participant c r AND fact (.recordRequest c rec r.formation.founder .administratorRequestedFromParticipant))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .promptlyMakeAvailableForInspection rec⟩

/- § 8010(b)
(b) If an innovation fails before the end of the sandbox participant’s regulatory sandbox period,
the sandbox participant must notify the Sandbox Administrator and report on actions taken to
ensure a counterparty has not been harmed as a result of the innovation’s failure. -/
def reportFailure (c : Company) (r : Register c) : Norm :=
  provision "§ 8010(b)" when
    actInForce AND ((let f := r.formation; participant c r AND fact (.ending c f.founder f.application .failedBeforeEnd)))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .reportFailureAndProtectiveAction⟩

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
def setPeriodicReportRequirementsByRule (c : Company) : Norm :=
  provision "§ 8012" when
    actInForce
  yields .may forAct ⟨c, .committee, .public, .setPeriodicReportRequirementsByRule⟩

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
def enterRegulatoryCooperationAgreements (c : Company) : Norm :=
  provision "§ 8012" when
    actInForce
  yields .may forAct ⟨c, .committee, .public, .enterRegulatoryCooperationAgreements⟩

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
def publishInterimReport (c : Company) : Norm :=
  provision "§ 8013" when
    actInForce
  yields .may forAct ⟨c, .committee, .public, .publishInterimReport⟩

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
def publishFinalReportWithinSixMonths (c : Company) : Norm :=
  provision "§ 8013" when
    actInForce
  yields .must forAct ⟨c, .committee, .public, .publishFinalReportWithinSixMonths⟩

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
def sendReportToLegislativeOfficersArchivesAndGovernor (c : Company) : Norm :=
  provision "§ 8013" when
    actInForce
  yields .must forAct ⟨c, .committee, .generalAssembly, .sendReportToLegislativeOfficersArchivesAndGovernor⟩

end Delaware
