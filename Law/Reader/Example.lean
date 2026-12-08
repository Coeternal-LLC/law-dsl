import Law.Core.RecordBook
import Law.Core.Temporal
import Law.Delaware.Calendar
import Law.Delaware.Chapter80.Admission.Approval

namespace Delaware.Example
open Legislation
/- § 81-201(b) “A certificate of formation must state ...”. The identifiers and
   documents below describe a fictional case for exercising the enacted rules. -/
def acme : Company := ⟨1⟩
def founder : Org := ⟨10⟩
def buyer : Human := ⟨20⟩
def formation : Formation acme :=
  { founder, application := ⟨7, ⟨1⟩⟩, certificate := ⟨1⟩, record := ⟨5⟩,
    signer := .organization founder,
    text := ⟨"Example AIC", "Example LLC", ⟨"1 Market St, Dover"⟩, ⟨19⟩, "Agent Inc.",
      ⟨"2 Market St, Dover"⟩, .managedAndConductedByArtificialIntelligenceAgent,
      ⟨"Accounting", "Prepare ledger summaries", "Bookkeeping services"⟩⟩ }
def initial : Register acme := ⟨formation, [], []⟩
def sale : Conveyance acme (.organization founder) (.individual buyer) := ⟨⟨2⟩⟩
def transferred : Register acme := ⟨formation, [.transfer ⟨90⟩ (.organization founder) (.individual buyer) sale], []⟩
def view : Perspective := ⟨.individual buyer, ⟨100⟩, ⟨100⟩⟩
def act : Act acme := ⟨11⟩
def reserve : Asset := ⟨17⟩

/- § 81-102(19) “the amount determined by the Secretary of State”. The signer
   argument and the indexed receipt must match the issuer declared by the law. -/
def evidence (issuer : Issuer) (q : Question) (value : q.ty.Value) (source : String)
    (ok : q.issuer = issuer := by rfl)
    (basis : SourceBasis issuer.requiresCitation := by exact ()) : Entry Question Person := by
  exact ⟨none, q, cast (congrArg (fun i => Receipt (Q := Question) i q) ok.symm) ⟨ok, value, source, ⟨0⟩, ⟨0⟩, none, basis⟩⟩
abbrev witness (q : Question) (value : q.ty.Value) (source : String)
    (ok : q.issuer = .witness := by rfl) := evidence .witness q value source ok

/- § 81-102(1)(d)–(e) “total assets exceeding the sum ... cash and cash equivalents
   at least equal to the minimum capital amount.” Values are cents. One asset,
   $1,200; fixed liabilities, $100; contingent liabilities, $50; minimum, $1,000. -/
def finances (point : Valuation acme) : List (Entry Question Person) := [
  evidence .secretary (.capitalParameter acme .minimumAmount) 100000 "Secretary determination 1",
  witness (.inventoryEvidence acme point [reserve] .completeValuedInventory) true "Asset inventory A",
  witness (.capitalFindings acme point .ableToContinueAsGoingConcern) true "Operating forecast A",
  witness (.capitalFindings acme point .sufficientCapitalForActualBusinesses) true "Capital budget A",
  witness (.capitalFindings acme point .canPayDebtsAsTheyFallDue) true "Maturity schedule A",
  witness (.balance acme point .fixedLiabilities) 10000 "Balance sheet A",
  witness (.balance acme point .contingentLiabilities) 5000 "Contingency register A",
  witness (.assetValue acme point reserve .cents) 120000 "Asset statement A",
  witness (.assetFeatures reserve .lawfulUSMoney) true "Asset statement A",
  witness (.assetFeatures reserve .demandOrDepositCredit) false "Asset statement A" ]

/- § 8002(f) “approval of a majority of the voting members”; § 8006(f) “the
   Sandbox Administrator shall authorize ... to create an AIC”. Six separate
   seats voted on one application. The other votes have no receipts. -/
def votes (count : Nat) := (votingSeats.take count).flatMap (fun seat =>
  [witness (.seatVote acme founder formation.application seat .present) true "Meeting minute M",
   witness (.seatVote acme founder formation.application seat .approved) true "Roll call M"])
def approvalRecords := votes 6 ++ [
  evidence .committee (.approvalDecision acme founder formation.application .sufficientUnderstandingAndPlan) true "Committee finding C",
  evidence .committee (.approvalDecision acme founder formation.application .writtenApprovalOrder) true "Order C",
  evidence .administrator (.authorization acme founder formation.application .issuedAuthorization) true "Authorization F" ]

/- § 81-114(a) “effective on the date and at the time the Secretary of State files the filing”.
   The two filings take effect immediately. Their identity is retained by each receipt. -/
def filed (f : Filing acme) (minute : Nat) := [
  witness (.filingTime acme f .filedAt) minute "Secretary filing log",
  witness (.filingFeatures acme f .physicallyFiled) true "Secretary filing log",
  witness (.filingFeatures acme f .futureDateSpecified) false "Filed instrument",
  witness (.filingFeatures acme f .terminationCertificatePhysicallyFiled) false "Termination register" ]

/- §§ 81-109(b), 81-113, 81-201. “The member identified in the original certificate
   of formation becomes the member when the certificate of formation becomes effective.”
   These are observations about the instrument and its signatory, the existing LLC,
   and its registered agent. The book contains no member, eligibility, or formation verdict. -/
def formationRecords := approvalRecords ++ filed formation.certificate 50 ++ [
  witness (.delawareLLCEntry founder .initialCertificateFiled) true "LLC register",
  witness (.organicFilingClock founder .limitedLiabilityCompany .filedAt) 0 "LLC filing stamp",
  witness (.organicFilingTiming founder .limitedLiabilityCompany .laterTimeSpecifiedInInstrument) false "LLC certificate",
  witness (.delawareLLCEntry founder .cancellationCertificateOnRegister) false "LLC register",
  witness (.llcCertificateEntry founder .executedByAuthorizedPerson) true "LLC instrument",
  witness (.llcCertificateEntry founder .statesLLCName) true "LLC instrument",
  witness (.llcCertificateEntry founder .givesRegisteredOfficeAddress) true "LLC instrument",
  witness (.llcCertificateEntry founder .namesRegisteredAgent) true "LLC instrument",
  witness (.llcCertificateEntry founder .agreementEnteredOrExisting) true "LLC instrument",
  witness (.nameReview formation.text.companyName .distinguishableFromDomesticForeignReservedAndSeriesNames) true "Name register",
  witness (.nameReview formation.text.companyName .prohibitedWordOrVariation) false "Name review",
  witness (.clientCount formation.text.registeredAgent .nonAICEntitiesServed) 51 "Agent roster",
  witness (.officeQualification formation.text.registeredAgent .solelyVirtualOrForwarding) false "Office inspection",
  witness (.filingRecord acme formation.certificate formation.record .isTextOfFiling) true "Filed copy",
  witness (.recordMedium acme formation.record .inscribedOnTangibleMedium) true "Filed copy",
  witness (.signature acme formation.signer formation.record .presentIntentToAuthenticateOrAdopt) true "Execution",
  witness (.signature acme formation.signer formation.record .tangibleSymbolExecutedOrAdopted) true "Execution",
  witness (.registerEvidence acme initial .completeChronologyOfInstrumentsAndCessationEvents) true "Original register" ] ++
  ([.delawareBusinessLicense, .inStateOffice, .normallyOpenForService, .officerDirectorOrManagingIndividualGenerallyPresent] : List OfficeQualificationField).map
    (fun field => witness (.officeQualification formation.text.registeredAgent field) true "Office inspection") ++
  ([.deliveredInWriting, .englishLanguage, .arabicOrRomanNumerals,
    .identifiesSignerNameAndCapacity, .requiredFeesAndTaxesPaid] : List FilingDeliveryField).map
    (fun field => witness (.filingDelivery acme formation.certificate formation.signer field) true "Delivered instrument") ++
  ([.matchesActualCertificateNoOtherInformation, .identifiesNamedMember, .identifiesAgentAtAddress, .officeInDelaware,
    .differsFromCompanyAndMemberPrincipalPlace, .reasonablyDetailedDescription] : List FiledTextField).map
    (fun field => witness (.filedText acme formation field) true "Filed text")

/- § 81-502(a) “100% of a member interest”; (b) “cannot become effective before
   the effectiveness of the filing of amendment or restatement”. -/
def transferRecords := filed sale.instrument 90 ++ [
  witness (.individualStatus buyer .living) true "Identity record",
  witness (.registerEvidence acme transferred .completeChronologyOfInstrumentsAndCessationEvents) true "Amended register",
  witness (.transferShare acme (.organization founder) (.individual buyer) sale .percentageOfEntireInterest) 100 "Instrument S" ] ++
  ([.agreementAmendedOrRestatedAdmittingBuyer, .certificateNamesBuyer, .transferExecuted] : List TransferInstrumentField).map
    (fun field => witness (.transferInstrument acme (.organization founder) (.individual buyer) sale field) true "Instrument S")

/- Section 4 “Six months from the date of this Act’s enactment”; § 8007(a)(2) “within
   24 months”; Section 5 “expires 36 months after ... enactment”. These are hypothetical dates. -/
def minuteOn (y : Int) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Nat :=
  (Std.Time.PlainDate.ofYearMonthDayClip (.ofInt y) m d).toDaysSinceUNIXEpoch.toInt.toNat * 1440
def dates := [
  witness (.legislativeDates .enactedAt) (minuteOn 2027 3 1) "Hypothetical enactment",
  witness (.legislativeDates .administratorPublicationAt) (minuteOn 2027 4 1) "Published implementation",
  witness (.legislativeEvents .implementationNoticePublished) true "Register of Regulations",
  witness (.legislativeEvents .subsequentAssemblyExtension) false "Legislative history",
  witness (.registrationTime acme founder formation.application .issuedAt) (minuteOn 2029 6 1) "Registration R" ]

/- § 81-405 “The member owes the AIC fiduciary duties of loyalty and care.”
   The minute-based company example and the calendar example are separate fictional timelines. -/
def companyBook : Book := records (formationRecords ++ transferRecords ++ finances .current ++ [
  witness (.legislativeDates .enactedAt) 0 "Hypothetical enactment",
  witness (.legislativeEvents .subsequentAssemblyExtension) false "Hypothetical legislative history" ])
def calendarBook : Book := records dates

/- § 8007(a)(2) “within 24 months of the date ... issues ... a registration
number”; draft § 5 “expires 36 months after ... enactment”. The starting state
can lead to either an early or a late registration. Both registrations fall
inside the legislatively computed sandbox window. -/
inductive RegistrationStage | implemented | early | late deriving Repr, DecidableEq
def registrationMinute : RegistrationStage → Nat
  | .implemented => minuteOn 2027 4 1
  | .early => minuteOn 2027 5 1
  | .late => minuteOn 2029 6 1
def sunsetModel : FiniteModel RegistrationStage Question Person where
  states := [.implemented, .early, .late]
  initial := [.implemented]
  next := fun | .implemented => [.early, .late] | _ => []
  view := fun s => ⟨.individual buyer, ⟨registrationMinute s⟩, ⟨registrationMinute s⟩⟩
  book := fun s =>
    let base := dates.filter (fun entry => decide (entry.question ≠
      Question.registrationTime acme founder formation.application .issuedAt))
    let registration := witness (.registrationTime acme founder formation.application .issuedAt)
      (registrationMinute s) "Hypothetical registration at this transition"
    records (if s == .implemented then base else registration :: base)

def sunsetInvariant : RegistrationStage → Condition
  | .implemented => .literal true
  | _ => NOT sandboxOpen OR NOT (testOverrun acme founder formation.application)
end Delaware.Example
