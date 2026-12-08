import Law.Delaware.Chapter81.General.Definitions

namespace Delaware
open Legislation

/- § 8005(b)
(b) An eligible sandbox applicant is eligible to apply to participate in the regulatory sandbox
if the eligible sandbox applicant meets all of the following: (1) Is an entity organized under
the laws of this State. (2) Is otherwise qualified to be a member of an artificially intelligent
company under Chapter 81 of this title. (3) Any other requirement established by the Sandbox
Administrator or Sandbox Committee. -/
def eligibleApplicant (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8005(b)" define "eligible sandbox applicant" as
    canServe (.organization o) AND fact (.eligibleExtras c o app .requirementsOfAdministratorAndCommitteeMet) AND
    OpenQuestion.term .applicantQualification

/- § 8005(c)(9)
(c)(2) of this section. (4) A description of the innovation desired to be tested, including
statements regarding all of the following: a. How the innovation would benefit the public. b. How
the innovation is or would be subject to regulation in the absence of the regulatory sandbox. c.
What risks the innovation will present to the public or to a person that is not a counterparty.
d. What risks will confront a counterparty while the counterparty uses the innovation or
interacts with the sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation
in the regulatory sandbox would enable a successful test of the innovation. f. How the eligible
sandbox applicant will ensure the data security of a counterparty’s or third party’s data that
may come into the control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A
description of the proposed testing plan, including estimated time periods for market entry,
market exit, and the pursuit of necessary licensure or authorization. (6) A plan for how the
eligible sandbox applicant will wind down the test under all of the following circumstances: a.
Following the eligible sandbox applicant’s ending of participation in the regulatory sandbox at
the conclusion of the regulatory sandbox period, including continuation or transition of the
eligible sandbox applicant’s ongoing obligation to a counterparty. b. Following the eligible
sandbox applicant’s voluntary ending participation in the regulatory sandbox before the
conclusion of the regulatory sandbox period, including how commercial relationships will be wound
down or terminated. c. Following the Sandbox Administrator’s or Sandbox Committee’s suspension or
revocation of the eligible sandbox applicant’s participation in the regulatory sandbox before the
conclusion of the eligible sandbox applicant’s regulatory sandbox period, including all of the
following: 1. A description of the emergency measures available to the eligible sandbox applicant
to promptly cease any unauthorized activity by the AI agent. 2. How the eligible sandbox
applicant will fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty.
(7) A description of any commercial obligations the eligible sandbox applicant anticipates would
exist beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for
continuing to fulfill the commercial obligation in the absence of the eligible sandbox
applicant’s participation in the regulatory sandbox. (8) A list of each Code provision,
regulation, or licensing requirement the eligible sandbox applicant is seeking to be exempted
from while participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant
is adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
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
participation in the regulatory sandbox. -/
def applicantCapitalization (_applicant : Org) : Condition :=
  under "§ 8005(c)(9)" define "capitalization of the applicant" as
    OpenQuestion.term .applicantCapital

end Delaware
