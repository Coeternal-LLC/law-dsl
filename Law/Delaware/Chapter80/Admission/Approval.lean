import Law.Delaware.Chapter80.Admission.Qualifications

namespace Delaware
open Legislation

/- § 8002(a)(1)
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
President Pro Tempore of the Senate. -/
def votingSeats : List (Fin 10) := List.finRange 10

/- § 8002(e)
(e) A quorum of the Sandbox Committee is a majority of the voting members of the Sandbox
Committee under paragraph (a)(1) of this section. -/
def quorum (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8002(e)" define "majority present" as
    .threshold 6 (votingSeats.map (fun seat => ⟨.seatVote c o app seat .present, rfl⟩))

/- § 8002(f)
(f) Official action by the Sandbox Committee requires the approval of a majority of the voting
members of the Sandbox Committee under paragraph (a)(1) of this section. -/
def committeeApproved (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8002(f)" define "majority of all voting seats approves this application" as
    .threshold 6 (votingSeats.map (fun seat => ⟨.seatVote c o app seat .approved, rfl⟩))

/- § 8006(d)–(g)
(d)(1) The Sandbox Administrator shall consult with each applicable agency before making a
recommendation to the Sandbox Committee regarding an application. (2) The Sandbox Administrator’s
consultation with an applicable agency may include requesting any of the following information
regarding an eligible sandbox applicant applying to participate in the regulatory sandbox: a.
Whether the applicable agency has previously done any of the following: 1. Issued a license or
other authorization to the eligible sandbox applicant. 2. Investigated, sanctioned, or pursued
legal action against the eligible sandbox applicant. b. Whether the eligible sandbox applicant
could obtain a license or other authorization from the applicable agency after the eligible
sandbox applicant ends participation in the regulatory sandbox. (3) The Sandbox Administrator’s
consultation with an applicable agency must include requesting whether the applicable agency will
approve that the Sandbox Committee grant an exemption to a Code provision, regulation, or
licensing requirement identified by the eligible sandbox applicant under § 8005(c)(8) of this
title that is administered or enforced by the applicable agency. (4) If an applicable agency does
not approve an exemption under paragraph (d)(3) of this section to a Code provision, regulation,
or licensing requirement administered or enforced by the applicable agency, the Sandbox
Administrator and Sandbox Committee are bound by the decision of the applicable agency. (5) The
Sandbox Committee has sole authority to approve an eligible sandbox applicant’s application to
participate in the regulatory sandbox and may set conditions or limitations on the approval,
including providing exemptions from only a subset of the Code provisions, regulations, or
licensing requirements identified by the eligible sandbox applicant under § 8005(c)(8) of this
title.
(e) The Sandbox Administrator, when making a recommendation to the Sandbox Committee regarding
the approval or denial of an eligible sandbox applicant’s application to participate in the
regulatory sandbox, and the Sandbox Committee, when determining whether to approve or deny an
eligible sandbox applicant’s application to participate in the regulatory sandbox, shall
determine whether the eligible sandbox applicant’s application contains sufficient information to
demonstrate that the eligible sandbox applicant has an adequate understanding of the innovation
and a sufficient plan to test, monitor, assess, and terminate the innovation while ensuring that
a counterparty is protected from a test’s failure.
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC.
(g) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Committee must specify in the order approving the
application the specific Code provisions, regulations, or licensing requirements that the
eligible sandbox applicant is exempted from during the eligible sandbox applicant’s participation
in the regulatory sandbox, which exemptions may not be other than those requested by the eligible
sandbox applicant under § 8005(c)(8) of this title. -/
def approval (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8006(d)–(g)" define "official committee approval of this application" as
    quorum c o app AND committeeApproved c o app AND
    fact (.approvalDecision c o app .sufficientUnderstandingAndPlan) AND
    fact (.approvalDecision c o app .writtenApprovalOrder)

/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
def authorizedToCreate (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8006(f)" define "authorization issued following official approval" as
    approval c o app AND fact (.authorization c o app .issuedAuthorization)

/- §§ 8005(b), 8006(f)
(b) An eligible sandbox applicant is eligible to apply to participate in the regulatory sandbox
if the eligible sandbox applicant meets all of the following: (1) Is an entity organized under
the laws of this State. (2) Is otherwise qualified to be a member of an artificially intelligent
company under Chapter 81 of this title. (3) Any other requirement established by the Sandbox
Administrator or Sandbox Committee.
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
def lawfulApplicantAuthorization (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§§ 8005(b), 8006(f)" define "authorization with independently established eligibility" as
    eligibleApplicant c o app AND authorizedToCreate c o app

end Delaware
