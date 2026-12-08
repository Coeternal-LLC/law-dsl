import Law.Delaware.Chapter81.General.Definitions
import Law.Delaware.Chapter81.General.FilingDates

namespace Delaware
open Legislation

/- § 81-502(a)–(b)
(a) A member may not transfer a member interest unless: (1) The member transfers 100% of a member
interest to a person that can serve as a member; (2) The operating agreement is amended or
restated to provide for the admission of the transferee as a member; and (3) The certificate of
formation is amended to state the name of the transferee member.
(b) A transfer of a member interest cannot become effective before the effectiveness of the
filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of this
section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. -/
def transferRequirements (c : Company) (seller buyer : Person) (x : Conveyance c seller buyer) : Condition :=
  under "§ 81-502(a)–(b)" define "whole interest, eligible transferee, amended agreement and effective certificate" as
    canServe buyer AND .equal (fact (.transferShare c seller buyer x .percentageOfEntireInterest)) (number 100) AND
    fact (.transferInstrument c seller buyer x .agreementAmendedOrRestatedAdmittingBuyer) AND
    fact (.transferInstrument c seller buyer x .certificateNamesBuyer) AND
    fact (.transferInstrument c seller buyer x .transferExecuted) AND effectiveFiling c x.instrument

end Delaware
