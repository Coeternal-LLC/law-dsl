import Law.Delaware.OpenQuestions
import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-114
§ 81-114. Effective date and time for filing. (a) A filing is effective on the date and at the
time the Secretary of State files the filing or at a future effective date and time specified in
the filing. (b) A future effective date and time cannot be more than 90 days after the date of
filing. If the filing specifies a future effective date but not a future effective time, then the
effective time is 12:01 a.m. on the effective date. -/
def filingEffectiveTime (c : Company) (f : Filing c) : Amount .minutes :=
  under "§ 81-114" define "effective date and time (future date without a time uses 12:01 a.m.)" as
    .ifElse (fact (.filingFeatures c f .futureDateSpecified))
      (.ifElse (fact (.filingFeatures c f .futureTimeSpecified)) (fact (.filingTime c f .futureEffectiveAt))
        (.plus (.dayStart (fact (.filingTime c f .futureEffectiveAt))) (number 1)))
      (fact (.filingTime c f .filedAt))

/- § 81-115
§ 81-115. Termination of filings before effectiveness. (a) A person may withdraw a filing before
the filing takes effect by delivering to the Secretary of State a certificate of termination. (b)
A certificate of termination must: (1) Be signed by the person permitted or required to sign the
filing being terminated; and (2) Identify the filing to be terminated. (c) On filing by the
Secretary of State of a certificate of termination, the action or transaction evidenced by the
terminated filing does not take effect. -/
def withdrawn (c : Company) (f : Filing c) : Condition :=
  under "§ 81-115" define "filing terminated before effectiveness" as
    fact (.filingFeatures c f .terminationCertificatePhysicallyFiled) AND
    (fact (.filingFeatures c f .identifiedAsInitialCertificate) AND
     fact (.filingFeatures c f .namedInitialMemberPersonallySignedTermination) OR
     OpenQuestion.term .historicalTerminationSigner) AND
    fact (.filingFeatures c f .identifiesFiling) AND
    .less (fact (.filingTime c f .terminationFiledAt)) (filingEffectiveTime c f)

/- §§ 81-114–115
§ 81-114. Effective date and time for filing. (a) A filing is effective on the date and at the
time the Secretary of State files the filing or at a future effective date and time specified in
the filing. (b) A future effective date and time cannot be more than 90 days after the date of
filing. If the filing specifies a future effective date but not a future effective time, then the
effective time is 12:01 a.m. on the effective date.
§ 81-115. Termination of filings before effectiveness. (a) A person may withdraw a filing before
the filing takes effect by delivering to the Secretary of State a certificate of termination. (b)
A certificate of termination must: (1) Be signed by the person permitted or required to sign the
filing being terminated; and (2) Identify the filing to be terminated. (c) On filing by the
Secretary of State of a certificate of termination, the action or transaction evidenced by the
terminated filing does not take effect. -/
def effectiveFiling (c : Company) (f : Filing c) : Condition :=
  under "§§ 81-114–115" define "filing in effect" as
    fact (.filingFeatures c f .physicallyFiled) AND
    atLeast .clock (filingEffectiveTime c f) AND
    atLeast (filingEffectiveTime c f) (fact (.filingTime c f .filedAt)) AND
    atLeast (.plus (.dayStart (fact (.filingTime c f .filedAt))) (number (90*1440)))
            (.dayStart (filingEffectiveTime c f)) AND NOT (withdrawn c f)

end Delaware
