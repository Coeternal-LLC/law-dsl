import Law.Authorities.Delaware.LLCAdmission
import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-501
§ 81-501. Nature of member interest. The member interest is personal property. -/
def interestIsProperty (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-501" when
    actInForce AND (member c r m)
  yields .countsAs forAct ⟨c, .person m, .person (.company c), .interestIsPersonalProperty⟩

/- 6 Del. C. §§ 18-101(13),(14), 18-301; draft § 81-201(a)
(14) “Person” means a natural person, partnership (whether general or limited), limited liability
company, trust (including a common law trust, business trust, statutory trust, voting trust or
any other form of trust), estate, association (including any group, organization, co-tenancy,
plan, board, council or committee), corporation, government (including a country, state, county
or any other governmental subdivision, agency or instrumentality), custodian, nominee or any
other individual or entity (or series thereof) in its own or any representative capacity, in each
case, whether domestic or foreign. -/
def reciprocalMembership (c : Company) (r : Register c) (o : Org) : Condition :=
  under "6 Del. C. §§ 18-101(13),(14), 18-301; draft § 81-201(a)" define "AIC holds membership in the LLC that independently holds the AIC interest" as
    formed c r.formation AND member c r (.organization o) AND directLLCAdmission o (.company c)

end Delaware
