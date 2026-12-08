import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 15 U.S.C. § 7003(b); draft § 81-902
§ 81-902. Relation to Electronic Signatures in Global and National Commerce Act. This chapter
modifies, limits, or supersedes the Electronic Signatures in Global and National Commerce Act, 15
U.S.C. § 7001 et seq., but does not modify, limit, or supersede 15 U.S.C. § 7001(c), or authorize
electronic delivery of any of the notices described in 15 U.S.C. § 7003(b). -/
def excludedElectronicDelivery (c : Company) (rec : FileRecord c) : Condition :=
  under "15 U.S.C. § 7003(b); draft § 81-902" define "excluded notice or document" as
    fact (.federalNotice c rec .courtOrderOrOfficialCourtDocumentConnectedToProceeding) OR
    fact (.federalNotice c rec .terminateUtility) OR
    fact (.federalNotice c rec .primaryResidenceCreditDefaultForeclosureEvictionOrCure) OR
    fact (.federalNotice c rec .cancelHealthOrLifeBenefitsExcludingAnnuities) OR
    fact (.federalNotice c rec .productRecallOrMaterialFailureEndangersHealthOrSafety) OR
    fact (.federalNotice c rec .accompaniesTransportationOrHandlingOfHazardousMaterials)

end Delaware
