import Law.Delaware.Chapter80.Program.Participants

namespace Delaware
open Legislation

/- § 8006(d)(3)–(5), (g)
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
def availableExemption (c : Company) (o : Org) (app : Application c o) (law : Provision) (agencies : List Agency) : Condition :=
  under "§ 8006(d)(3)–(5), (g)" define "requested exemption approved by each administering or enforcing agency" as
    fact (.appExemption c o app law .requestedInApplication) AND
    fact (.agencyList c o app law agencies .allAdministeringOrEnforcingAgencies) AND
    together (agencies.map (fun agency => fact (.agencyPosition c o app law agency .approvesExemption)))

/- §§ 8003(c),(d), 8006(g)
(c) Except as provided under subsection (d) of this section, an eligible sandbox applicant’s
participation in the regulatory sandbox exempts the eligible sandbox applicant from Code
provisions, regulations, or licensing requirements, as authorized by the Sandbox Committee under
§ 8006(g) of this title.
(d) All of the following apply to an eligible sandbox applicant authorized to participate in the
regulatory sandbox: (1) The eligible sandbox applicant is not immune from civil damages for acts
or omissions under this chapter. (2) The eligible sandbox applicant is subject to all criminal
and consumer protection laws of this State. (3) The eligible sandbox applicant is subject to
liability arising under Chapter 81 of this title.
(g) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Committee must specify in the order approving the
application the specific Code provisions, regulations, or licensing requirements that the
eligible sandbox applicant is exempted from during the eligible sandbox applicant’s participation
in the regulatory sandbox, which exemptions may not be other than those requested by the eligible
sandbox applicant under § 8005(c)(8) of this title. -/
def exempt (c : Company) (r : Register c) (law : Provision) (agencies : List Agency) : Condition :=
  under "§§ 8003(c),(d), 8006(g)" define "operative sandbox exemption" as
    let f := r.formation
    participant c r AND availableExemption c f.founder f.application law agencies AND
    fact (.appExemption c f.founder f.application law .identifiedInOrder) AND
    NOT (fact (.appExemption c f.founder f.application law .criminalOrConsumerProtectionLaw) OR
         fact (.appExemption c f.founder f.application law .civilDamagesOrChapter81Liability))

end Delaware
