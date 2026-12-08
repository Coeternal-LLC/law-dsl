import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-102(24)
(24) “Record,” used as a noun, means information: a. Inscribed on a tangible medium; or b. Stored
in an electronic or other medium and retrievable in perceivable form. -/
def record (c : Company) (r : FileRecord c) : Condition :=
  under "§ 81-102(24)" define "record" as
    fact (.recordMedium c r .inscribedOnTangibleMedium) OR (fact (.recordMedium c r .storedInMedium) AND
      fact (.recordMedium c r .perceivablyRetrievable))

/- § 81-102(26)
(26) “Sign” means, with present intent to authenticate or adopt a record: a. Execute or adopt a
tangible symbol; or b. Attach to or logically associate with the record an electronic symbol,
sound, or process. -/
def signedBy (c : Company) (p : Person) (r : FileRecord c) : Condition :=
  under "§ 81-102(26)" define "sign" as
    record c r AND fact (.signature c p r .presentIntentToAuthenticateOrAdopt) AND
    (fact (.signature c p r .tangibleSymbolExecutedOrAdopted) OR
    fact (.signature c p r .electronicSymbolSoundOrProcessAttachedOrAssociated))

end Delaware
