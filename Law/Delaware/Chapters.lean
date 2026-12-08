import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-101(a); draft §§ 1–3
(a) This chapter may be called the Artificial Intelligence Company Act. -/
inductive SubtitleVChapter | regulatorySandbox | artificialIntelligenceCompanyAct
  deriving Repr, DecidableEq

def SubtitleVChapter.number : SubtitleVChapter → Nat
  | .regulatorySandbox => 80
  | .artificialIntelligenceCompanyAct => 81

end Delaware
