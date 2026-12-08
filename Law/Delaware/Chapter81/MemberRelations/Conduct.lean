import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-404
§ 81-404. Action by member. The member must document any action the member takes in a signed
record. -/
def documentedAction (c : Company) (a : Act c) (p : Person) (r : FileRecord c) : Condition :=
  under "§ 81-404" define "action documented in a signed record" as
    fact (.actionRecord c a p r .recordDescribesAct) AND signedBy c p r

/- § 81-404
§ 81-404. Action by member. The member must document any action the member takes in a signed
record. -/
def documentMemberAct (c : Company) (r : Register c) (m : Person) (a : Act c) : Norm :=
  provision "§ 81-404" when
    actInForce AND (member c r m AND fact (.actorConduct c a m .tookAction))
  yields .must forAct ⟨c, .person m, .person (.company c), .documentInSignedRecord a⟩

/- § 81-405
§ 81-405. Standard of conduct. The member owes the AIC fiduciary duties of loyalty and care. -/
def loyalty (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-405" when
    actInForce AND (member c r m)
  yields .must forAct ⟨c, .person m, .person (.company c), .exerciseLoyalty⟩

/- § 81-405
§ 81-405. Standard of conduct. The member owes the AIC fiduciary duties of loyalty and care. -/
def care (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-405" when
    actInForce AND (member c r m)
  yields .must forAct ⟨c, .person m, .person (.company c), .exerciseCare⟩

end Delaware
