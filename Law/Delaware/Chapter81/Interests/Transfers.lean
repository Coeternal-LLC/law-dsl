import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-502(a)–(c)
(a) A member may not transfer a member interest unless: (1) The member transfers 100% of a member
interest to a person that can serve as a member; (2) The operating agreement is amended or
restated to provide for the admission of the transferee as a member; and (3) The certificate of
formation is amended to state the name of the transferee member.
(b) A transfer of a member interest cannot become effective before the effectiveness of the
filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of this
section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member.
(c) On becoming the member, the transferee becomes liable for all obligations of the transferor. -/
def actuallyTransferred (c : Company) (r : Register c) (seller buyer : Person)
    (x : Conveyance c seller buyer) : Condition :=
  let initialState := (r.formation, ([] : List (Change c)), (Term.literal false : Condition))
  let (_, _, occurred_) := r.changes.foldl (fun (state : Formation c × List (Change c) × Condition) ev =>
    let (f, prior, occurred) := state
    let qualifies := match ev with
      | .cessation .. => Term.literal false
      | .transfer time from_ to_ instrument =>
        .literal (decide (from_ = seller) && decide (to_ = buyer) && decide (instrument.instrument = x.instrument)) AND
        atLeast .clock (number time.minute) AND .atTime time
          (replay ⟨f, prior, []⟩ from_ AND transferRequirements c from_ to_ instrument)
    (f, prior ++ [ev], occurred OR qualifies)) initialState
  under "§ 81-502(b)" define "transfer actually took effect in the register" as
    .provided (completeRegister c r) occurred_

/- § 81-502(c)
(c) On becoming the member, the transferee becomes liable for all obligations of the transferor. -/
def assumeTransferorObligation (c : Company) (r : Register c) (seller buyer : Person) (x : Conveyance c seller buyer) (a : Act c) : Norm :=
  provision "§ 81-502(c)" when
    actInForce AND (actuallyTransferred c r seller buyer x AND fact (.transferDebt c a seller buyer .obligationOfTransferor))
  yields .liable forAct ⟨c, .person buyer, .person seller, .assumeTransferorObligations a⟩

end Delaware
