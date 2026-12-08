import Law.Authorities.Delaware.PublicRecords
import Law.Delaware.Chapter80.Records.Confidentiality
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- 29 Del. C. § 10002(o); draft § 8011(a)
(o) “Public record” is information of any kind, owned, made, used, retained, received, produced,
composed, drafted or otherwise compiled or collected, by any public body, relating in any way to
public business, or in any way of public interest, or in any way related to public purposes,
regardless of the physical form or characteristic by which such information is stored, recorded
or reproduced. For purposes of this chapter, the following records shall not be deemed public: -/
def publicRecord (c : Company) (rec : FileRecord c) (o : Org) (app : Application c o) (r : Register c) (requester : Human) : Condition :=
  under "29 Del. C. § 10002(o); draft § 8011(a)" define "public record" as
    .provided (fact (.recordSource c rec o .identifiedOriginator)) (
    fact (.publicBodyRecord c rec .ownedMadeUsedRetainedReceivedByPublicBody) AND
    fact (.publicBodyRecord c rec .relatesToPublicBusinessOrPublicPurposes) AND
      NOT ((actInForce AND sandboxConfidential c rec o app r) OR fact (.otherDisclosureExemption c rec .specificallyExemptByOtherStatuteOrCommonLaw) OR
      enumeratedFOIAExclusion c rec requester))

/- 29 Del. C. § 10003(a)
(a) All public records shall be open to inspection and copying during regular business hours by
the custodian of the records for the appropriate public body. Reasonable access to and reasonable
facilities for copying of these records shall not be denied to any citizen. -/
def inspectPublicRecord (c : Company) (rec : FileRecord c) (o : Org) (app : Application c o) (r : Register c) (h : Human) : Norm :=
  provision "29 Del. C. § 10003(a)" when
    publicRecord c rec o app r h AND fact (.foiaCitizen h .delawareCitizen)
  yields .may forAct ⟨c, .person (.individual h), .state, .inspectOrCopyDuringRegularBusinessHours rec⟩

/- § 8011(b)
(b) The Sandbox Administrator or Sandbox Committee may disclose a record of an eligible sandbox
applicant or sandbox participant that is submitted or obtained under this chapter to any of the
following: (1) An applicable agency or another agency of this State. (2) A federal agency. (3) A
representative of a foreign country that has regulatory or supervisory authority over the
activities of the eligible sandbox applicant or sandbox participant. (4) A federal, state, or
county grand jury in response to a lawful subpoena. (5) The State Auditor or Inspector General,
as applicable, for the purpose of conducting an audit or other review authorized by other law of
this State. -/
def committeeMayShareRecord (c : Company) (rec : FileRecord c) (o : Org) (app : Application c o) (r : Register c) (recipient : Person) : Norm :=
  provision "§ 8011(b)" when
    actInForce AND (sandboxConfidential c rec o app r AND (fact (.disclosureRecipients c rec recipient .stateAgency) OR
      fact (.disclosureRecipients c rec recipient .federalAgency) OR
      fact (.disclosureRecipients c rec recipient .foreignRegulatoryRepresentativeWithAuthority) OR
      fact (.disclosureRecipients c rec recipient .grandJuryWithLawfulSubpoena) OR
      fact (.disclosureRecipients c rec recipient .auditorOrInspectorForAuthorizedAudit)))
  yields .may forAct ⟨c, .committee, .person recipient, .discloseToAuthorizedRecipient rec⟩

end Delaware
