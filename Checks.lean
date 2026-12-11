import Law.Modules.LegalEnglish
import Law
import Law.Reader.Example

/- The negative examples mention binders only inside terms that must fail elaboration. -/
set_option linter.unusedVariables false

namespace Delaware.Checks
open Legislation Example

/- § 81-102(1) “exceeding the sum”; “at least equal”. An invented legal
   verdict cannot be inserted in the evidence book. Only individual questions have receipts. -/
#guard (adequatelyCapitalized acme .current [reserve]).eval companyBook view == some true
#guard (adequatelyCapitalized acme .current [reserve, reserve]).eval companyBook view == none
#guard (adequatelyCapitalized acme (.atAct act) [reserve]).eval companyBook view == none
#guard (adequatelyCapitalized acme (.afterDistribution act) [reserve]).eval companyBook view == none
example (organization : Org) : True := by
  fail_if_success let _ := adequatelyCapitalized organization .current []
  fail_if_success let _ := witness (adequatelyCapitalized acme .current []) true "unsupported"
  trivial

/- § 81-102(19) “amount determined by the Secretary of State.”
   An observation by the administrator has a different issuer. Cents cannot be
   compared to days, even though both use natural numbers underneath. -/
example : True := by
  fail_if_success let _ := evidence .administrator (.capitalParameter acme .minimumAmount) 20 "wrong issuer"
  fail_if_success let _ := Term.less (minimumCapitalAmount acme) (number (u := .days) 10)
  trivial

/- §§ 8002(e),(f) “a majority of the voting members”. An absent ballot is
   unknown. Six different votes establish approval. Repeating one vote does not. -/
#guard (committeeApproved acme founder formation.application).eval (records (votes 6)) view == some true
#guard (committeeApproved acme founder formation.application).eval (records (votes 5)) view == none
#guard (committeeApproved acme founder formation.application).eval (records ((List.replicate 10 (votes 1)).flatten)) view == none
#guard (committeeApproved acme founder ⟨99, ⟨1⟩⟩).eval (records (votes 6)) view == none
#guard (approval acme founder formation.application).eval companyBook view == some true
#guard (eligibleApplicant acme founder formation.application).eval companyBook view == none

/- §§ 81-114, 81-201, 81-401, 81-502 “the transferor ceases to be the member”.
   The same company register is queried before and after the effective time.
   A new member's accrued duties are derived from the changed register. -/
#guard (formed acme formation).eval companyBook view == some true
#guard (member acme transferred (.organization founder)).eval companyBook {view with valid := ⟨89⟩} == some true
#guard (member acme transferred (.individual buyer)).eval companyBook {view with valid := ⟨89⟩} == some false
#guard (member acme transferred (.individual buyer)).eval companyBook view == some true
#guard (member acme transferred (.organization founder)).eval companyBook view == some false
#guard ((loyalty acme transferred (.individual buyer)).apply? companyBook view).isSome
#guard ((loyalty acme transferred (.organization founder)).apply? companyBook view).isNone

/- § 81-502(a)(1) “100% of a member interest”. A 50% instrument is void.
   A stale purported second disposition by the original seller cannot divest the buyer. -/
private def half : Entry Question Person :=
  witness (.transferShare acme (.organization founder) (.individual buyer) sale .percentageOfEntireInterest) 50 "Half instrument"
#guard (transferRequirements acme (.organization founder) (.individual buyer) sale).eval (records [half]) view == some false
private def second : Register acme :=
  {transferred with changes := transferred.changes ++ [.transfer ⟨95⟩ (.organization founder) (.individual ⟨88⟩) ⟨⟨3⟩⟩]}
private def afterSecond := records (formationRecords ++ transferRecords ++
  [witness (.registerEvidence acme second .completeChronologyOfInstrumentsAndCessationEvents) true "Full history"])
#guard (member acme second (.individual buyer)).eval afterSecond view == some true
#guard (member acme second (.individual ⟨88⟩)).eval afterSecond view == some false

/- § 81-102(7) “covered proceeding”; § 81-303(c) “at the time of the alleged
   action or omission”. Two acts of the same company, or the same serial in two
   companies, are distinct. Evidence for one proceeding and person cannot travel. -/
example {c : Company} (s t : Suit c) (a : Act c) (m n : Person) (registry : Register c)
    (proof : Receipt (Q := Question) Issuer.witness (.theory c s a m .actionAgainstMember)) : True := by
  fail_if_success exact (show Receipt (Q := Question) Issuer.witness (.theory c t a m .actionAgainstMember) from proof)
  fail_if_success exact (show Receipt (Q := Question) Issuer.witness (.theory c s a n .actionAgainstMember) from proof)
  fail_if_success let _ := coveredProceeding c registry a m buyer
  trivial
example {left right : Company} (a : Act left) (s : Suit right) (p : Person) (r : Register right) (ctx : KnowledgeContext right) : True := by
  fail_if_success let _ := liabilityShield right r ctx s a p []
  trivial
example (p : Human) : True := by
  fail_if_success let _ := counterparty acme initial p (⟨7, act, ⟨3⟩⟩ : Deal acme)
  fail_if_success let _ := manager acme initial (.individual p) p
  trivial

/- § 81-103 “at the time in question”. A specific answer is visible only in the
   intended observer's log, during its valid interval, after its record time.
   Conflicting receipts with the same record time leave the answer unresolved. -/
private def personal : Entry Question Person :=
  ⟨some (.individual buyer), .individualStatus buyer .living, ⟨rfl, true, "Personal log", ⟨20⟩, ⟨10⟩, some ⟨30⟩, ()⟩⟩
#guard (individual buyer).eval (records [personal]) ⟨.individual buyer, ⟨15⟩, ⟨19⟩⟩ == none
#guard (individual buyer).eval (records [personal]) ⟨.individual buyer, ⟨15⟩, ⟨20⟩⟩ == some true
#guard (individual buyer).eval (records [personal]) ⟨.individual ⟨77⟩, ⟨15⟩, ⟨20⟩⟩ == none
#guard (individual buyer).eval (records [personal]) ⟨.individual buyer, ⟨30⟩, ⟨100⟩⟩ == none
#guard (individual buyer).eval (records [witness (.individualStatus buyer .living) true "R1",
  witness (.individualStatus buyer .living) false "R2"]) view == none

/- Draft §§ 4–5 and §§ 8003(b), 8007(a)(2). Actual calendar arithmetic
   gives a test window beyond both sunsets. -/
#guard implementation.eval calendarBook view == some (minuteOn 2027 4 1)
#guard sandboxEnd.eval calendarBook view == some (minuteOn 2029 10 1)
#guard actExpiry.eval calendarBook view == some (minuteOn 2030 3 1)
#guard (testEnd acme founder formation.application).eval calendarBook view == some (minuteOn 2031 6 1)
#guard (testOverrun acme founder formation.application).eval calendarBook view == some true
#guard Term.calendarShift (minuteOn 2028 1 31) 1 == minuteOn 2028 2 29
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example

/- § 81-102(1)(d),(e) “exceeding” assets and “at least equal” liquidity.
   Exactly covering liabilities and minimum capital fails the strict assets test. -/
private def revalue (n : Nat) := records ((finances .current).filter (fun e =>
    !decide (e.question = .assetValue acme .current reserve .cents)) ++
    [witness (.assetValue acme .current reserve .cents) n "Replacement valuation"])
#guard (adequatelyCapitalized acme .current [reserve]).eval (revalue 115000) view == some false
#guard (adequatelyCapitalized acme .current [reserve]).eval (revalue 115001) view == some true
#guard (cashEquivalent reserve).eval (records [witness (.maturity reserve .originalAtPurchase) 4 "Security terms"]) view == some false
#guard (cash reserve).eval (records [
  witness (.assetFeatures reserve .demandOrDepositCredit) true "Demand deposit",
  witness (.assetFeatures reserve .pledged) true "Pledge"]) view == some false

/- § 81-106 “must contain ... ‘AIC’”; “must not contain the word ... ‘bank’”.
   The substring test for the marker and the word test for exclusions differ. -/
private def nameBook (n : String) := records [
  witness (.nameReview n .distinguishableFromDomesticForeignReservedAndSeriesNames) true "Name search",
  witness (.nameReview n .prohibitedWordOrVariation) false "Variation review"]
#guard (permittedName "MOSAIC Labs").eval (nameBook "MOSAIC Labs") view == some true
#guard (permittedName "Trust, AIC").eval (nameBook "Trust, AIC") view == some false
#guard (permittedName "Example LLC").eval (nameBook "Example LLC") view == some false

/- § 81-109(b) “more than 50 entities that are not AICs”.
   A literal count of 50 fails even when the other details are unknown. -/
#guard (qualifiedRegisteredAgent founder).eval (records [
  witness (.clientCount founder .nonAICEntitiesServed) 50 "Agent roster"]) view == some false

/- § 81-205(d) “An operating agreement may not ... Authorize the AIC to have
   more than 1 member”. Recording such a term cannot make it govern. -/
#guard (agreementControls acme .multipleMembers).eval (records [
  witness (.agreementAddresses acme .multipleMembers .hasTerm) true "Agreement"]) view == some false
example : True := by
  fail_if_success let _ : FormationText acme founder := {formation.text with website := "example.org"}
  trivial

/- § 8006(d)(4) “bound by the decision of the applicable agency”; (g) “may not
   be other than those requested”. A veto is tied to one law and one application. -/
private def measure : Provision := ⟨4⟩
private def regulator : Agency := ⟨5⟩
private def exemptionBase := [
  witness (.appExemption acme founder formation.application measure .requestedInApplication) true "Request",
  witness (.agencyList acme founder formation.application measure [regulator] .allAdministeringOrEnforcingAgencies) true "Roster"]
#guard (availableExemption acme founder formation.application measure [regulator]).eval (records (exemptionBase ++ [
  evidence (.agency regulator) (.agencyPosition acme founder formation.application measure regulator .approvesExemption) false "Refusal"])) view == some false
#guard (availableExemption acme founder formation.application measure [regulator]).eval (records (exemptionBase ++ [
  evidence (.agency regulator) (.agencyPosition acme founder formation.application ⟨55⟩ regulator .approvesExemption) true "Another measure"])) view == none

/- 6 Del. C. § 12B-101(1) “unauthorized acquisition ... compromises the security,
   confidentiality, or integrity of personal information”; § 12B-102(d) “exceeds 500”.
   A receipt for one resident, or one incident, cannot establish a breach for another. -/
private def incident : Incident acme := ⟨88, .organization founder⟩
private def breachFacts : List (Entry Question Person) := [
  witness (.personalData acme incident buyer .delawareResident) true "Resident record",
  witness (.personalData acme incident buyer .firstNameOrInitial) true "Affected document",
  witness (.personalData acme incident buyer .lastName) true "Affected document",
  witness (.personalData acme incident buyer .socialSecurity) true "Affected document",
  witness (.personalData acme incident buyer .publicFromGovernmentOrWidelyDistributedMedia) false "Data provenance",
  witness (.acquisition acme incident buyer .unauthorized) true "Incident report",
  witness (.acquisition acme incident buyer .computerized) true "Incident report",
  witness (.acquisition acme incident buyer .compromisedConfidentiality) true "Incident report",
  witness (.acquisition acme incident buyer .employeeOrAgent) false "Personnel record",
  witness (.acquisition acme incident buyer .renderedUnusableUnreadableOrIndecipherable) false "Data inspection",
  witness (.breachResponse acme incident buyer .conductsBusinessInDelaware) true "Business records",
  witness (.breachResponse acme incident buyer .ownsOrLicensesData) true "Data license",
  witness (.breachResponse acme incident buyer .sufficientEvidenceOfAcquisition) true "Investigation",
  witness (.breachResponse acme incident buyer .reasonablyDeterminesHarmUnlikely) false "Investigation"]
#guard (breachOfSecurity acme incident buyer).eval (records breachFacts) view == some true
#guard (breachOfSecurity acme ⟨89, .organization founder⟩ buyer).eval (records breachFacts) view == none
#guard (breachOfSecurity acme incident ⟨21⟩).eval (records breachFacts) view == none
#guard ((notifyResident acme incident buyer buyer).apply? (records (breachFacts ++ [
  witness (.deadlineException acme incident buyer .lawEnforcementRequestedDelay) false "Incident file"])) view).isSome
#guard (alsoNotifyAG acme incident buyer buyer).eval (records (breachFacts ++ [
  witness (.affectedResidents acme incident .numberToNotify) 500 "Notification list"])) view == some false
#guard (alsoNotifyAG acme incident buyer buyer).eval (records (breachFacts ++ [
  witness (.affectedResidents acme incident .numberToNotify) 501 "Notification list"])) view == some true

/- § 81-116(d) “except for purposes of § 81-103(d) ... and as to persons
   relying ... and adversely affected”. The correction has two different effective times. -/
private def correctionBook : Book := records [
  witness (.filingFeatures acme ⟨1⟩ .futureDateSpecified) false "First filing",
  witness (.filingTime acme ⟨1⟩ .filedAt) 10 "First filing",
  witness (.filingTime acme ⟨2⟩ .filedAt) 40 "Correction",
  witness (.reliance acme ⟨1⟩ ⟨2⟩ (.individual buyer) .reliedOnUncorrectedFiling) true "Reliance",
  witness (.reliance acme ⟨1⟩ ⟨2⟩ (.individual buyer) .adverselyAffected) true "Detriment",
  witness (.reliance acme ⟨1⟩ ⟨2⟩ (.organization founder) .reliedOnUncorrectedFiling) false "Company record"]
#guard (correctionTime acme ⟨1⟩ ⟨2⟩ (.individual buyer) .ordinary).eval correctionBook view == some 40
#guard (correctionTime acme ⟨1⟩ ⟨2⟩ (.organization founder) .ordinary).eval correctionBook view == some 10
#guard (correctionTime acme ⟨1⟩ ⟨2⟩ (.organization founder) .deemedKnowledge).eval correctionBook view == some 40

/- § 81-407(a) “Notwithstanding § 81-406”. Unresolved exceptions block the
   lower permission. Strict conflicts and cyclic superiorities are diagnosed. -/
private def normal : Candidate Question := ⟨"406", .allow, .defeasible, .literal true⟩
private def exception_ : Candidate Question := ⟨"407", .forbid, .defeasible, .literal true⟩
#guard resolve companyBook view [normal, exception_] [] == .conflict
#guard resolve companyBook view [normal, exception_] [⟨"407", "406"⟩] == .determined .forbid
#guard resolve companyBook view [normal, {exception_ with guard := .gap "407" "missing valuation"}] [⟨"407","406"⟩] == .unresolved
#guard resolve companyBook view [normal, exception_] [⟨"407","406"⟩, ⟨"406","407"⟩] == .invalidDraft "cyclic priority"
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example
/- § 8002(f) “Official action by the Sandbox Committee requires the approval of
   a majority”. A different sitting cannot supply votes for the decision at issue. -/
#guard (committeeApproved acme founder ⟨7, ⟨2⟩⟩).eval companyBook view == none

/- § 81-116(d) “as to persons relying on the uncorrected filing and adversely
   affected by the correction”; § 81-502(b) “the transferee becomes the member”.
   The ordinary query stops on a known correction to a title instrument. -/
private def disputed := { transferred with corrections := [(sale.instrument, ⟨19⟩)] }
private def disputedBook := records (formationRecords ++ transferRecords ++ [
  witness (.registerEvidence acme disputed .completeChronologyOfInstrumentsAndCessationEvents) true "Register with correction",
  witness (.filingFeatures acme ⟨19⟩ .physicallyFiled) true "Filed correction" ])
#guard (member acme disputed (.individual buyer)).eval disputedBook view == none

/- § 81-102(7) “civil or administrative ... arising out of or related to the business
   of the AIC”; § 81-904 “in connection with any covered proceeding”. -/
private def suitBook := records [
  witness (.proceedingFacts acme ⟨7⟩ .administrative) true "Docket seven",
  witness (.proceedingFacts acme ⟨7⟩ .concernsBusinessOfCompany) true "Docket seven" ]
#guard (coveredProceeding acme initial ⟨7⟩ (.individual buyer) buyer).eval suitBook view == some true
#guard (coveredProceeding acme initial ⟨8⟩ (.individual buyer) buyer).eval suitBook view == none

/- § 81-103(e) “a fact that the AI Agent possesses”; § 81-303(d)(2) “knew or
   should have known the conduct was outside the AIC’s statement of purpose”.
   The fact known includes the identity of the actual act. -/
private def factBook := records [
  witness (.knowledge acme (.individual buyer) (.outsidePurpose acme act) .actuallyKnows) true "Acknowledged observation" ]
#guard (knows acme initial ⟨7⟩ (.organization founder) (.individual buyer) ⟨3⟩ (.outsidePurpose acme act)).eval factBook view == some true
#guard (knows acme initial ⟨7⟩ (.organization founder) (.individual buyer) ⟨3⟩ (.outsidePurpose acme ⟨12⟩)).eval factBook view == none
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example

/- § 81-207(d) “the member, any former member, and the manager”.
   The seller retains insider status after disposition. The prospective buyer
   has never held membership immediately before the effective transfer. -/
#guard (heldMembership acme transferred (.organization founder)).eval companyBook view == some true
#guard (heldMembership acme transferred (.individual buyer)).eval companyBook {view with valid := ⟨89⟩} == some false
#guard (outsiderMayRely acme transferred sale.instrument (.organization founder)).eval companyBook view == some false

/- § 81-103(a)(2) “or other law”. An application giving effect to an outside
   source must supply its identity as well as the case-specific evidence. -/
private abbrev externalQuestion : Question := Question.lawfulActivity acme act .permittedUnderGoverningLaw
private def citedBook : Book := records <|
  (ExternalSource.identify "Example legislature" "Example licensing act § 4").toList.map fun basis =>
    evidence (.otherLaw "law applicable to the proposed activity") externalQuestion true
      "Fictional licensing record" (basis := basis)
#guard (ExternalSource.identify "Example legislature" "   ").isNone
#guard Option.getD (α := Bool) ((fact externalQuestion : Condition).eval citedBook view) false
#guard (((fact externalQuestion : Condition).explain citedBook view).splitOn "Example licensing act § 4").length == 2
example : True := by
  fail_if_success let _ := evidence (.otherLaw "law applicable to the proposed activity") externalQuestion true "no legal source"
  trivial
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example
/- § 8006(a)(2) “within 10 business days of the filing”. This fictional office
calendar closes on the second day after filing. The tenth open day is day 11.
A gap in the calendar leaves the deadline unestablished. -/
private def officeDay (day : Nat) (opens : Bool) : Entry Question Person :=
  ⟨none, .administratorCalendar .officeScheduledToOpenForOrdinaryBusiness,
    ⟨rfl, opens, "Published calendar", ⟨0⟩, ⟨day * 1440⟩, some ⟨(day+1) * 1440⟩, ()⟩⟩
private def datedApplication :=
  witness (.applicationDate acme founder formation.application .filedAt) 500 "Application filing stamp"
private def officeCalendar := (List.range 12).map fun d => officeDay d (d != 2)
#guard (reviewDeadline acme founder formation.application).eval (records (datedApplication :: officeCalendar)) view == some (11*1440+1439)
#guard (reviewDeadline acme founder formation.application).eval (records [datedApplication, officeDay 1 true]) view == none
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example

/- § 81-102(27) “nature, purpose, and scope of the business”.
   A missing component in the operative certificate cannot establish this definition. -/
#guard (statementOfPurpose acme formation).eval companyBook view == some true
private def missingPurpose := {formation with text := {formation.text with
  statementOfPurpose := {formation.text.statementOfPurpose with scope := ""}}}
#guard (statementOfPurpose acme missingPurpose).eval companyBook view == some false

/- 6 Del. C. § 18-201(b) “at the time of the filing ... or at any later date or time specified”.
   A deferred filing does not reach effect early. A date for another organic form cannot supply
   the LLC's missing date. -/
private def orgDates := [
  witness (.organicFilingClock founder .limitedLiabilityCompany .filedAt) 5 "Filed",
  witness (.organicFilingTiming founder .limitedLiabilityCompany .laterTimeSpecifiedInInstrument) true "Deferred" ]
#guard (organicCertificateEffective founder .limitedLiabilityCompany).eval
  (records (orgDates ++ [witness (.organicFilingClock founder .limitedLiabilityCompany .specifiedEffectiveAt) 101 "Effective date"])) view == some false
#guard (organicCertificateEffective founder .limitedLiabilityCompany).eval
  (records (orgDates ++ [witness (.organicFilingClock founder .corporation .specifiedEffectiveAt) 90 "Other form"])) view == none

/- § 8008(c)(3) “a dispute arising out of or in connection with a transaction”.
   A docket, activity and system are all part of the input key. -/
private def deal : Deal acme := ⟨9, act, ⟨3⟩⟩
private def linkedSuit := records [
  witness (.transactionDispute acme deal ⟨1⟩ .arisesFromOrConnectedWithTransaction) true "Fictional complaint" ]
#guard ((fact (.transactionDispute acme {deal with activity := ⟨12⟩} ⟨1⟩ .arisesFromOrConnectedWithTransaction)).eval linkedSuit view).isNone
#guard ((fact (.transactionDispute acme deal ⟨2⟩ .arisesFromOrConnectedWithTransaction)).eval linkedSuit view).isNone

/- § 81-903 “which can be given effect without the invalid provision”. -/
#guard sever [⟨"a", []⟩, ⟨"b", ["a"]⟩, ⟨"c", ["b"]⟩, ⟨"d", []⟩] ["a"] == ["a", "b", "c"]

/- § 81-205(b) “If the operating agreement does not address a matter, this chapter governs”.
   An authorized departure from a default, and a higher source invalidating a field, have
   separately observable effects. -/
private def ranked (name source : String) (direction : Direction) (binding : Binding) : Ranked Question where
  citation := name
  stance := direction
  strength := .defeasible
  guard := .literal true
  source := source
  field := "member relations"
  choice := .literal true
  binding := binding
  specificity := 0
  published := ⟨0⟩
  appliesFrom := ⟨0⟩
  inForce := .literal true
  retroactivityAuthorized := .literal false
private def rankRules := [ranked "statute" "Act" .forbid .defaultRule, ranked "term" "Agreement" .allow .defaultRule]
#guard (resolveRanked companyBook view rankRules [⟨"Act","Agreement"⟩] [] []).decision == .determined .forbid
#guard (resolveRanked companyBook view rankRules [⟨"Act","Agreement"⟩] [] [⟨"statute","term",.literal true⟩]).decision == .determined .allow
#guard (resolveRanked companyBook view rankRules [⟨"Act","Agreement"⟩]
  [⟨"Act", .field "member relations", .literal true⟩] []).invalidated == ["term"]
end Delaware.Checks

namespace Delaware.Checks
open Legislation Example
/- Draft § 5 “unless extended by subsequent action of the General Assembly”.
   A reachable late registration is a witness. Limiting the scenario to early
   registrations satisfies the invariant. Missing records stay inconclusive. -/
#guard checkInvariant sunsetModel sunsetInvariant == .counterexample [.implemented, .late]
#guard checkInvariant {sunsetModel with next := fun | .implemented => [.early] | _ => []}
  sunsetInvariant == .holds
#guard checkInvariant {sunsetModel with book := fun _ => records []}
  sunsetInvariant == .missingEvidence [.implemented, .early]
end Delaware.Checks

-- [old Proviso] Checks of the first Proviso surface.
namespace LegalEnglishChecks
open Legislation Delaware
private def first (_ : Unit) : Formula Question := .literal true
private def second (_ : Unit) : Formula Question := .literal false
example : (legal_condition "first and second" at ()) = Term.both (first ()) (second ()) := rfl
example : (legal_condition "first or second" at ()) = Term.either (first ()) (second ()) := rfl
example : (legal_condition "it is false that second" at ()) = Term.neg (second ()) := rfl
#check_failure (legal_condition "first plus second" at ())
#check_failure (legal_condition "first or second and first" at ())
#check_failure (legal_condition "first unless second" at ())
example : (legal_definition "1" "“Both” means first and second." at ()).meaning = Term.both (first ()) (second ()) := rfl
example : (legal_definition "1" "“Both” means first and second." at ()).term = "Both" := rfl
example : (legal_definition "1" "Either means first or second." at ()).meaning = Term.either (first ()) (second ()) := rfl
#check_failure (legal_definition "1" "“Both” means first and second" at ())
#check_failure (legal_definition "1" "“First or second” means first." at ())
#check_failure (legal_definition "1" "“Both” means first means second." at ())
end LegalEnglishChecks

-- [old Proviso] Checks of the first Proviso surface.
namespace LegalEnglishChecks
open Legislation Delaware

phrasebook Payments (amount : Nat) where
  | "The trustee" => "trustee"
  | "pay the fee" => fun (who : String) => (who, amount)
  | "the instrument permits payment" => (Term.literal false : Formula Question)
  | "the trustee holds office" => (Term.literal true : Formula Question)

private def payment : Rule Question (String × Nat) :=
  legal_rule "5.3" "The trustee may pay the fee when the trustee holds office and the instrument permits payment." using Payments(25)

example : payment.force = .may := rfl
example : payment.condition = .both (.literal true) (.literal false) := rfl
example : payment.consequence = ("trustee", 25) := rfl
-- A local definition with the requested spelling cannot extend the selected phrasebook.
#check_failure (let «the bank consents» := (Term.literal true : Formula Question)
                legal_condition "the bank consents" using Payments(25))
#check_failure (legal_rule "5.3" "The trustee might pay the fee." using Payments(25) : Rule Question (String × Nat))
#check_failure (legal_rule "5.3" "The trustee may pay a dividend." using Payments(25) : Rule Question (String × Nat))
#check_failure (legal_rule "5.3" "The trustee may pay the fee." using Payments("wrong type") : Rule Question (String × Nat))
private def eligibility : LegalEnglish.Limit Question (String × Nat) :=
  legal_limit "5.3" "The trustee may pay the fee only when the trustee holds office." using Payments(25)
example : (eligibility.restrict payment rfl rfl).condition = .both (.literal true) payment.condition := rfl
#check_failure (legal_rule "5.3" "The trustee may pay the fee only when the trustee holds office." using Payments(25) : Rule Question (String × Nat))
#check_failure (legal_limit "5.3" "The trustee may pay the fee when the trustee holds office." using Payments(25) : LegalEnglish.Limit Question (String × Nat))
end LegalEnglishChecks

-- [old Proviso] Checks of the first Proviso surface.
namespace LegalEnglishChecks
open Legislation Delaware

phrasebook Parties (person : String) (amount : Nat) where
  | "the trustee" => person
  | "the agent" => (11 : Nat)
  | "the supplier" => (12 : Nat)

phrasebook Transactions (person : String) (amount : Nat) where
  | "pay" => fun (payer : String) (payee : Nat) => (payer, payee, amount)
  | "holds office" => fun (person : String) => (Term.literal (person == "Ada") : Formula Question)

private def toAgent : Rule Question (String × Nat × Nat) :=
  legal_rule "5.3" "The trustee may pay the agent when the trustee holds office." composing Parties with Transactions("Ada", 25)
private def toSupplier : Rule Question (String × Nat × Nat) :=
  legal_rule "5.3" "The trustee may pay the supplier." composing Parties with Transactions("Ada", 25)
example : toAgent.consequence = ("Ada", 11, 25) := rfl
example : toAgent.condition = .literal true := rfl
example : toSupplier.consequence = ("Ada", 12, 25) := rfl
#check_failure (legal_rule "5.3" "The agent may pay the trustee." composing Parties with Transactions("Ada", 25) : Rule Question (String × Nat × Nat))
#check_failure (legal_rule "5.3" "The trustee may pay the stranger." composing Parties with Transactions("Ada", 25) : Rule Question (String × Nat × Nat))
end LegalEnglishChecks

-- [old Proviso] Checks of the first Proviso surface.
namespace LegalEnglishChecks
open Legislation Delaware

phrasebook Recognition where
  | "a decision" => (⟨"motion A", .literal true⟩ : LegalEnglish.Evidenced Question String)
  | "a written act" => fun (decision : String) => decision
  | "the agreement has been executed" => (Term.literal true : Formula Question)
  | "the office signs the record" => (Term.literal false : Formula Question)

private def writing : Rule Question String :=
  legal_recognition "2.2" "Once the agreement has been executed, a decision counts as a written act if the office signs the record." using Recognition()
example : writing.force = .countsAs := rfl
example : writing.condition = .both (.both (.literal true) (.literal false)) (.literal true) := rfl
example : (legal_condition "first, second, or first" at ()) =
    Term.either (Term.either (first ()) (second ())) (first ()) := rfl
#check_failure (legal_condition "first and second, or first" at ())

end LegalEnglishChecks

-- [old Proviso] Checks of the first Proviso surface.
namespace LegalEnglishChecks
open Legislation Delaware LegalEnglish

phrasebook Records where
  | "the manager has signed" => fun (documents : Relative Question Nat) =>
      Term.both (.literal true) (documents.describes 7)
  | "the Director has approved" => fun (document : Nat) => (Term.literal (document == 7) : Formula Question)

example : (legal_condition "the manager has not signed what the Director has not approved" using Records()) =
    Term.neg (.both (.literal true) (.neg (.literal true))) := rfl
example : (legal_condition "the manager has signed what the Director has not approved" using Records()) =
    Term.both (.literal true) (.neg (.literal true)) := rfl
example : (legal_condition "it is false that it is false that first" at ()) =
    Term.neg (.neg (first ())) := rfl

private def code (source : String) :=
  match Conditions.parse source with | .error d => d.code | .ok _ => "ok"

#guard code "the manager has not signed what the Director has not approved and second" == "CLAUSE_SCOPE"
#guard code "first or second and third" == "MIXED_CONNECTIVE"
#guard code "first and/or second" == "AND_OR"
#guard code "SUBJECT to clause 1" == "PRIORITY"
#guard code "first provided, however, that second" == "PROVISO"
#guard code "not first" == "NEG_PLACEMENT"
#guard code "first or" == "EMPTY_LITERAL"
#guard code "first, second" == "BAD_LIST"
#guard code "first!" == "BAD_CHAR"
#guard code (String.intercalate " and " (List.replicate (Conditions.maxOperands + 1) "first")) == "RESOURCE_LIMIT"
#guard code (String.join (List.replicate (Conditions.maxNegations + 1) "it is false that ") ++ "first") == "RESOURCE_LIMIT"
#check_failure (legal_rule "1" "Notwithstanding clause one, The trustee may pay the fee." using Payments(25) : Rule Question (String × Nat))

end LegalEnglishChecks
