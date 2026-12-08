import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 11 U.S.C. § 301(a),(b)
The commencement of a voluntary case under a chapter of this title constitutes an order for
relief under such chapter. -/
def voluntaryOrderForRelief (p : Person) : Condition :=
  under "11 U.S.C. § 301(a),(b)" define "order for relief by commencement of a voluntary case" as
    fact (.voluntaryBankruptcy p .petitionFiledByDebtorWithBankruptcyCourt) AND
    fact (.voluntaryBankruptcy p .eligibleUnderChapter)

end Delaware
