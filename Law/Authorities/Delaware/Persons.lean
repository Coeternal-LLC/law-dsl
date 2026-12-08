import Law.Authorities.Delaware.EntityFormation

namespace Delaware
open Legislation

/- 1 Del. C. § 302(15)
(15) “Person” and “whoever” respectively include corporations, companies, associations, firms,
partnerships, societies and joint-stock companies, as well as individuals. -/
inductive TitleOneForm
  | corporation | company | association | firm | partnership | society | jointStockCompany
  deriving Repr, DecidableEq

/- 1 Del. C. § 302(15)
(15) “Person” and “whoever” respectively include corporations, companies, associations, firms,
partnerships, societies and joint-stock companies, as well as individuals. -/
def titleOnePerson (p : Person) : Condition :=
  under "1 Del. C. § 302(15)" define "person (inclusive statutory enumeration)" as
    match p with
    | .individual _ => .literal true
    | .organization o => alternatives [delawareCorporation o, delawareLLC o, delawareLP o,
        delawareTrust o, fact (.personForm o .corporation), fact (.personForm o .company), fact (.personForm o .association), fact (.personForm o .firm), fact (.personForm o .partnership), fact (.personForm o .society), fact (.personForm o .jointStockCompany),
        OpenQuestion.term .otherPerson]
    | .company _ => OpenQuestion.term .companyAsPerson
    | .agent _ => OpenQuestion.term .managerAsPerson

end Delaware
