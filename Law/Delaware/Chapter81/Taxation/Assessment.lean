import Law.Delaware.Chapter81.Formation.Certificate
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-802(a)
(a) Every AIC must pay an annual tax, for the use of this State, in the amount of $1,000. -/
def annualTax : Amount .cents :=
  under "§ 81-802(a)" define "annual tax in US cents" as
    number 100000

/- § 81-802(a),(b)
(a) Every AIC must pay an annual tax, for the use of this State, in the amount of $1,000.
(b) The annual tax is due and payable on June 1 in the calendar year following the year of
formation and annually on June 1 thereafter. -/
def annualTaxUnpaid (c : Company) (f : Formation c) (year : Nat) : Condition :=
  under "§ 81-802(a),(b)" define "annual tax unpaid after June 1 in a year following formation" as
    .less (.civilYear (filingEffectiveTime c f.certificate)) (number year) AND
    atLeast .clock (number (((Std.Time.PlainDate.ofYearMonthDayClip (.ofInt year) 6 2).toDaysSinceUNIXEpoch.toInt.toNat)*1440)) AND
    .less (fact (.taxLedger c year .annualTaxPaymentCredited)) annualTax

/- § 81-802(g),(h)
(g) If any annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1)
The AIC ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary
of State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
def inTaxGoodStanding (c : Company) (tax : TaxPeriod c) : Condition :=
  under "§ 81-802(g),(h)" define "no unpaid annual taxes, penalties or fees" as
    .provided (formed c tax.formation AND .equal (.civilYear (filingEffectiveTime c tax.formation.certificate)) (number tax.firstYear) AND
               .equal (.civilYear .clock) (number tax.asOfYear) AND
               .literal (decide (tax.firstYear ≤ tax.asOfYear))) (
      .equal (fact (.taxArrears c .unpaidPenaltyOrFee)) (number 0) AND
      together ((List.range (tax.asOfYear - tax.firstYear)).map (fun i =>
        NOT (annualTaxUnpaid c tax.formation (tax.firstYear + i + 1)))))

/- § 81-802(a),(b)
(a) Every AIC must pay an annual tax, for the use of this State, in the amount of $1,000.
(b) The annual tax is due and payable on June 1 in the calendar year following the year of
formation and annually on June 1 thereafter. -/
def payAnnualTax (c : Company) (f : Formation c) (year : Nat) : Norm :=
  { (provision "§ 81-802(a),(b)" when
    actInForce AND (formed c f AND .less (.civilYear (filingEffectiveTime c f.certificate)) (number year))
  yields .must forAct ⟨c, .person (.company c), .state, .payAnnualTaxForState year⟩) with amount := some annualTax, schedule := .byTime (number (((Std.Time.PlainDate.ofYearMonthDayClip (.ofInt year) 6 2).toDaysSinceUNIXEpoch.toInt.toNat)*1440-1)) }

end Delaware
