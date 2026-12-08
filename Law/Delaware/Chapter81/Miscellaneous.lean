import Law.Authorities.Federal.ElectronicSignatures
import Law.Delaware.Calendar
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-901
§ 81-901. Reservation of power to amend or repeal. The General Assembly may amend or repeal all
or part of this chapter at any time with all AICs governed by the amendment or repeal. -/
def amendOrRepeal (c : Company) (law : Provision) : Norm :=
  provision "§ 81-901" when
    actInForce
  yields .empowered forAct ⟨c, .generalAssembly, .public, .amendOrRepealChapter law⟩

/- § 81-903
§ 81-903. Severability clause. If any provision of this chapter or its application to any person
or circumstance is held invalid, the invalidity does not affect other provisions or applications
of this chapter which can be given effect without the invalid provision or application, and to
this end the provisions of this chapter are severable. -/
def severableApplication (c : Company) (a : Act c) (law : Provision) : Condition :=
  under "§ 81-903" define "independently effective remainder" as
    fact (.severability c a law .heldInvalidAsApplied) AND
    fact (.severability c a law .canGiveOtherApplicationIndependentEffect)

/- § 81-902; 15 U.S.C. §§ 7001–7003
§ 81-902. Relation to Electronic Signatures in Global and National Commerce Act. This chapter
modifies, limits, or supersedes the Electronic Signatures in Global and National Commerce Act, 15
U.S.C. § 7001 et seq., but does not modify, limit, or supersede 15 U.S.C. § 7001(c), or authorize
electronic delivery of any of the notices described in 15 U.S.C. § 7003(b). -/
def canDisplaceESign (c : Company) (law : Provision) (rec : FileRecord c) : Condition :=
  under "§ 81-902; 15 U.S.C. §§ 7001–7003" define "permitted scope of displacement" as
    fact (.esignDisplacement c law .qualifiesForStateVariationUnder7002) AND
      NOT (fact (.esignDisplacement c law .affectsConsumerConsent7001c)) AND NOT (excludedElectronicDelivery c rec)

end Delaware
