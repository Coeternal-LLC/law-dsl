import Law.Delaware.Chapter81.General.FilingDates

namespace Delaware
open Legislation

/- § 81-116(a)–(c)
(a) A person may correct or nullify a filing if: (1) Any information in the filing was inaccurate
at the time of the filing; or (2) The filing was defectively signed.
(b) To correct or nullify a filing, a person must deliver to the Secretary of State a certificate
of correction.
(c) A certificate of correction: (1) May not state a future effective date or time; (2) Must
identify the filing to be corrected or nullified; (3) In the case of a correction, must specify
the inaccuracy or defect to be corrected and correct the inaccuracy or defect; and (4) In the
case of a nullification, must state that the filing is null and void. -/
def validCorrection (c : Company) (original corrective : Filing c) : Condition :=
  under "§ 81-116(a)–(c)" define "certificate correcting or nullifying a filing" as
    (fact (.correction c original corrective .inaccurateAtFiling) OR fact (.correction c original corrective .defectiveSignature)) AND
    fact (.correction c original corrective .certificateDelivered) AND
    fact (.correction c original corrective .identifiesOriginal) AND
    fact (.correction c original corrective .noFutureDate) AND (fact (.correction c original corrective .specifiesAndCorrectsDefect) OR
      fact (.correction c original corrective .statesNullAndVoid)) AND fact (.filingFeatures c corrective .physicallyFiled)

/- § 81-116(d)
(d) A certificate of correction is effective as of the effective time of the filing that it
corrects or nullifies except for purposes of § 81-103(d) of this title and as to persons relying
on the uncorrected filing and adversely affected by the correction or nullification. For those
purposes and as to those persons, the certificate of correction is effective when filed. -/
inductive CorrectionPurpose | ordinary | deemedKnowledge
  deriving DecidableEq

/- § 81-116(d)
(d) A certificate of correction is effective as of the effective time of the filing that it
corrects or nullifies except for purposes of § 81-103(d) of this title and as to persons relying
on the uncorrected filing and adversely affected by the correction or nullification. For those
purposes and as to those persons, the certificate of correction is effective when filed. -/
def correctionTime (c : Company) (original corrective : Filing c) (p : Person) (useFor : CorrectionPurpose) : Amount .minutes :=
  under "§ 81-116(d)" define "effective time of a valid correction for this observer and purpose" as
    .ifElse (.literal (decide (useFor = .deemedKnowledge)) OR
      (fact (.reliance c original corrective p .reliedOnUncorrectedFiling) AND
        fact (.reliance c original corrective p .adverselyAffected)))
      (fact (.filingTime c corrective .filedAt)) (filingEffectiveTime c original)

/- § 81-116(d)
(d) A certificate of correction is effective as of the effective time of the filing that it
corrects or nullifies except for purposes of § 81-103(d) of this title and as to persons relying
on the uncorrected filing and adversely affected by the correction or nullification. For those
purposes and as to those persons, the certificate of correction is effective when filed. -/
def correctionApplies (c : Company) (original corrective : Filing c) (p : Person) (useFor : CorrectionPurpose) : Condition :=
  under "§ 81-116(d)" define "correction applies to this person" as
    validCorrection c original corrective AND atLeast .clock (correctionTime c original corrective p useFor)

end Delaware
