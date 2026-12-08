import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-202(a),(b)
(a) The member may amend or restate the certificate of formation at any time to change the name,
registered office, name of the registered agent, or statement of purpose of the AIC. The member
must amend the certificate of formation to admit a new member under § 81-502 of this title.
(b) To amend the AIC’s certificate of formation, the AIC or the member must file a certificate of
amendment stating: (1) The name of the AIC; and (2) The text of the amendment. -/
def amendCertificate (c : Company) (r : Register c) (m : Person) (f : Filing c) : Norm :=
  provision "§ 81-202(a),(b)" when
    actInForce AND (member c r m AND fact (.amendment c f m .changesNameOfficeAgentNameOrPurpose) AND
      fact (.amendment c f m .statesTextOfAmendmentAndCompanyName))
  yields .may forAct ⟨c, .person m, .secretary, .amendCertificate f⟩

/- § 81-202(d)
(d) If the AIC or the member knows that any information in a certificate of formation was
inaccurate when the certificate was filed or has become inaccurate, the member must promptly file
a certificate of correction or a certificate of amendment correcting the information. -/
def mustCorrectInaccurateCertificate (c : Company) (r : Register c) (m : Person) (f : Filing c) : Norm :=
  provision "§ 81-202(d)" when
    actInForce AND (member c r m AND fact (.amendment c f m .knownInaccurateWhenFiledOrSince))
  yields .must forAct ⟨c, .person m, .secretary, .promptlyFileCorrectingAmendmentOrCorrection f⟩

end Delaware
