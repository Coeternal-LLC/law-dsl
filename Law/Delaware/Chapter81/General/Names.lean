import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-106
§ 81-106. Permitted names. (a) The name of an AIC must contain the phrase “Artificial
Intelligence Company” or the abbreviation “A.I.C.” or “AIC”. (b) The name of an AIC may contain
the name of the member. (c) The name of an AIC must be distinguishable from the name of any
domestic entity, any registered series of a domestic entity, any foreign entity qualified to do
business in this State, and any name reserved for use by the Secretary of State. (d) The name
must not contain the word “trust,” “bank”, or any variation thereof. -/
def permittedName (name : String) : Condition :=
  under "§ 81-106" define "permitted name" as
    .literal (["Artificial Intelligence Company", "A.I.C.", "AIC"].any (fun word => (name.splitOn word).length > 1)) AND
    fact (.nameReview name .distinguishableFromDomesticForeignReservedAndSeriesNames) AND
    .literal (!((name.toLower.split (fun (ch : Char) => !ch.isAlphanum)).any (fun word => word == "bank".toSlice || word == "trust".toSlice))) AND
    NOT (fact (.nameReview name .prohibitedWordOrVariation))

/- § 81-107
§ 81-107. Reserving a name. The exclusive right to use a name may be reserved by: (1) Any person
intending to organize an AIC that will use that name; or (2) Any AIC that proposes to change its
name. -/
def reserveName (c : Company) (p : Person) (name : String) : Condition :=
  under "§ 81-107" define "exclusive reservation of a name" as
    permittedName name AND (fact (.reservationPlan c p name .intendsToOrganizeAICUsingName) OR
      (.literal (p == .company c) AND fact (.reservationPlan c p name .existingCompanyProposesNameChange)))

end Delaware
