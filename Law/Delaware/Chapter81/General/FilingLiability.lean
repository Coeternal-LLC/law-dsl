import Law.Delaware.Chapter81.MemberRelations.Membership

namespace Delaware
open Legislation

/- § 81-112
§ 81-112. Liability for inaccurate information. (a) If a filing contains inaccurate information,
a person that suffers loss from relying on the information may recover damages from: (1) The
person that signed the filing; (2) A person that caused another to sign the filing; (3) The AIC;
or (4) The member. (b) A person may only recover damages from a person that knew the information
in the filing was inaccurate at the time of filing. -/
def filingDamages (c : Company) (r : Register c) (f : Filing c) (p claimant : Person) (info : Information) : Condition :=
  under "§ 81-112" define "recover damages for reliance on inaccurate information" as
    fact (.filingLoss c f p claimant info .inaccurateInformation) AND
    fact (.filingLoss c f p claimant info .sufferedLossByReliance) AND
    fact (.filingLoss c f p claimant info .knewInaccuracyAtFiling) AND (fact (.filingLoss c f p claimant info .signedOrCausedSignature) OR
      .literal (p == .company c) OR member c r p)

end Delaware
