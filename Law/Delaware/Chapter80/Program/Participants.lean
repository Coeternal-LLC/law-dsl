import Law.Delaware.Chapter81.MemberRelations.Membership

namespace Delaware
open Legislation

/- § 8001(16)
(16) “Sandbox participant” means an eligible sandbox applicant whose application to participate
in the regulatory sandbox is approved under this chapter and that serve as the sole member of the
sandbox-authorized AIC. -/
def participant (c : Company) (r : Register c) : Condition :=
  under "§ 8001(16)" define "sandbox participant" as
    let f := r.formation
    eligibleApplicant c f.founder f.application AND approval c f.founder f.application AND
    member c r (.organization f.founder)

end Delaware
