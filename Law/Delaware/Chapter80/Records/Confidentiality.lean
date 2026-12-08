import Law.Delaware.Chapter80.Program.Participants

namespace Delaware
open Legislation

/- § 8001(10)
(10)a. “Record” means information that meets any of the following: 1. Is inscribed on a tangible
medium. 2. Is stored in an electronic or other medium and retrievable in perceivable form. b.
“Record” includes all information and data that an AI agent receives as input or creates as
output. -/
def sandboxRecord (c : Company) (r : FileRecord c) : Condition :=
  under "§ 8001(10)" define "record for chapter 80" as
    record c r OR fact (.recordMedium c r .aiInput) OR fact (.recordMedium c r .aiOutput)

/- § 8011(a)
(a) A record of an eligible sandbox applicant or sandbox participant that is submitted to or
obtained by the Sandbox Administrator or Sandbox Committee in implementing, administering, or
enforcing this chapter, including a report required under § 8012(a) of this title, is not a
public record, as defined under § 10002 of Title 29, and is not subject to inspection, copying,
or disclosure under § 10003 of Title 29. -/
def sandboxConfidential (c : Company) (rec : FileRecord c) (o : Org) (app : Application c o) (r : Register c) : Condition :=
  under "§ 8011(a)" define "applicant or participant record outside public access" as
    sandboxRecord c rec AND fact (.recordOrigin c rec o .originatedWithNamedOrganization) AND
    (eligibleApplicant c o app OR (.literal (o == r.formation.founder) AND participant c r)) AND
    fact (.recordOrigin c rec o .submittedOrObtainedInProgram) AND
    fact (.recordOrigin c rec o .adminOrCommitteeCustody)

end Delaware
