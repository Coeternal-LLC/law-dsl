import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 1 Del. C. § 302(12)
(12) “Money” or “dollars” means lawful money of the United States. -/
def money (asset : Asset) : Condition :=
  under "1 Del. C. § 302(12)" define "money" as
    fact (.assetFeatures asset .lawfulUSMoney)

end Delaware
