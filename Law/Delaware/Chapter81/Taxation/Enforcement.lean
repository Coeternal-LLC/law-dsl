import Law.Delaware.Chapter81.Taxation.Assessment

namespace Delaware
open Legislation

/- § 81-803(a)
(a) If an AIC has not paid an annual tax for 3 years, then the Secretary of State must cancel its
certificate of formation. -/
def taxCancellation (c : Company) (f : Formation c) (year : Nat) : Norm :=
  provision "§ 81-803(a)" when
    actInForce AND (formed c f AND annualTaxUnpaid c f year AND atLeast .clock (.shiftMonths (number (((Std.Time.PlainDate.ofYearMonthDayClip (.ofInt year) 6 1).toDaysSinceUNIXEpoch.toInt.toNat)*1440)) 36))
  yields .must forAct ⟨c, .secretary, .person (.company c), .cancelFormationCertificateForThreeUnpaidYears year⟩

/- § 81-802(h)
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
def filingBar (c : Company) (f : Filing c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-802(h)" when
    actInForce AND (NOT (inTaxGoodStanding c tax))
  yields .mustNot forAct ⟨c, .secretary, .person (.company c), .acceptCompanyCertificate f⟩

/- § 81-802(d)
(d) If the AIC fails to pay the annual tax on or before June 1 in any year, the Secretary of
State may assess a penalty on any late payment and may assess interest on any unpaid amounts at a
rate prescribed in any guidelines, rules, or regulations the Secretary of State establishes. -/
def assessLateTaxPenalty (c : Company) (f : Formation c) (year : Nat) : Norm :=
  provision "§ 81-802(d)" when
    actInForce AND (formed c f AND annualTaxUnpaid c f year)
  yields .may forAct ⟨c, .secretary, .person (.company c), .assessLateTaxPenalty year⟩

/- § 81-802(d)
(d) If the AIC fails to pay the annual tax on or before June 1 in any year, the Secretary of
State may assess a penalty on any late payment and may assess interest on any unpaid amounts at a
rate prescribed in any guidelines, rules, or regulations the Secretary of State establishes. -/
def assessInterestAtPrescribedRate (c : Company) (f : Formation c) (year : Nat) : Norm :=
  provision "§ 81-802(d)" when
    actInForce AND (formed c f AND annualTaxUnpaid c f year)
  yields .may forAct ⟨c, .secretary, .person (.company c), .assessPrescribedInterestOnUnpaidAmounts year⟩

/- § 81-802(f)
(f) The annual tax is a debt of the AIC with first priority in the event of insolvency. -/
def taxDebtPriority (c : Company) (f : Formation c) (year : Nat) : Norm :=
  provision "§ 81-802(f)" when
    actInForce AND (formed c f AND annualTaxUnpaid c f year)
  yields .countsAs forAct ⟨c, .person (.company c), .state, .taxDebtHasFirstPriorityInInsolvency year⟩

/- § 81-802(g)(2)
(g) If any annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1)
The AIC ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary
of State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid. -/
def barBusinessUntilPayment (c : Company) (s : Suit c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-802(g)(2)" when
    actInForce AND (NOT (inTaxGoodStanding c tax) AND fact (.taxPetition c s .secretaryReferred) AND
      fact (.taxPetition c s .gaveFiveDaysNotice))
  yields .may forAct ⟨c, .attorneyGeneral, .chancery, .applyToBarBusinessUntilPayment s⟩

/- § 81-802(i)
(i) The failure to pay an annual tax does not impair any contract, deed, mortgage, security
interest, lien, or act of the AIC or prevent the AIC from defending any action, suit, or
proceeding with any court of this State. -/
def defendDespiteTaxArrears (c : Company) (s : Suit c) (tax : TaxPeriod c) : Norm :=
  provision "§ 81-802(i)" when
    actInForce AND (NOT (inTaxGoodStanding c tax))
  yields .may forAct ⟨c, .person (.company c), .hearingCourt c s, .defendDespiteTaxArrears s⟩

/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
def maintainListOfCancelledCompanies (c : Company) (year : Nat) : Norm :=
  provision "§ 81-803(b)" when
    actInForce
  yields .must forAct ⟨c, .secretary, .public, .maintainListOfCancelledCompanies year⟩

/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
def publishListOnlineForOneWeekByOctober31 (c : Company) (year : Nat) : Norm :=
  provision "§ 81-803(b)" when
    actInForce
  yields .must forAct ⟨c, .secretary, .public, .publishListOnlineForOneWeekByOctober31 year⟩

/- § 81-803(b)
(b) The Secretary of State must maintain a list of the cancelled AICs, publish the list on or
before October 31 of each calendar year on the Internet or similar medium for a period of 1 week,
and advertise the website or other address where the list can be accessed in at least 1 newspaper
of general circulation in the State of Delaware. -/
def advertiseAddressInDelawareNewspaperOfGeneralCirculation (c : Company) (year : Nat) : Norm :=
  provision "§ 81-803(b)" when
    actInForce
  yields .must forAct ⟨c, .secretary, .public, .advertiseAddressInDelawareNewspaperOfGeneralCirculation year⟩

end Delaware
