import Law.Authorities.Delaware.Persons
import Law.Delaware.Chapter81.Management.Manager

namespace Delaware
open Legislation

/- § 81-102(22); 1 Del. C. § 302(15)
(22) “Person” means: a. A person, as defined in § 302 of Title 1; and b. When used with respect
to the manager, an AI agent. -/
def personForManagerContext (c : Company) (r : Register c) (p designator : Person) (agent : Software) : Condition :=
  under "§ 81-102(22); 1 Del. C. § 302(15)" define "person when the term refers to the manager" as
    match p with
    | .agent a => .literal (decide (a = agent)) AND manager c r designator agent
    | .company company => .literal (decide (company = c)) AND formed c r.formation
    | _ => titleOnePerson p

end Delaware
