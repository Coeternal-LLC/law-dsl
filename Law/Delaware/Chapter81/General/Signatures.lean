import Law.Delaware.Calendar
import Law.Delaware.Chapter81.General.Records
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-111
§ 81-111. Signing filings. (a) The person that will become the initial member must sign the
initial certificate of formation. (b) Except as provided in this chapter, the member must sign
all other filings. (c) If an AIC has dissolved and has no member, the person winding up the AIC’s
affairs must sign the filing. The filing must indicate the capacity of the person signing the
filing. (d) An agent may sign a filing on behalf of the person that must sign the filing. The
filing must affirm that the agent has authority to sign it. (e) A person that signs a filing
affirms under penalty of perjury that the information in the filing is accurate. -/
def signedFor (c : Company) (f : Filing c) (rec : FileRecord c) (principal signer : Person) : Condition :=
  under "§ 81-111" define "filing signed by required person or authorized agent" as
    fact (.filingRecord c f rec .isTextOfFiling) AND signedBy c signer rec AND
      (.literal (decide (principal = signer)) OR (fact (.authorityToSign c f principal signer .actingAsAgentOfPrincipal) AND
    fact (.authorityToSign c f principal signer .filingAffirmsAuthority)))

/- § 81-111(e)
(e) A person that signs a filing affirms under penalty of perjury that the information in the
filing is accurate. -/
def perjuryAffirmation (c : Company) (f : Filing c) (rec : FileRecord c) (signer : Person) : Norm :=
  provision "§ 81-111(e)" when
    actInForce AND (fact (.filingRecord c f rec .isTextOfFiling) AND signedBy c signer rec)
  yields .countsAs forAct ⟨c, .person signer, .state, .affirmAccuracyUnderPenaltyOfPerjury f⟩

end Delaware
