import Law.Authorities.Delaware.Money

namespace Delaware
open Legislation

/- § 81-102(4)
(4)a. “Cash” means: 1. Money; 2. Currency; or 3. A credit balance in any demand or deposit
account. b. “Cash” does not include a credit balance in a demand or deposit account that is
pledged as collateral or otherwise restricted. -/
def cash (asset : Asset) : Condition :=
  under "§ 81-102(4)" define "cash" as
    (money asset OR fact (.assetFeatures asset .currency) OR fact (.assetFeatures asset .demandOrDepositCredit)) AND
    NOT (fact (.assetFeatures asset .demandOrDepositCredit) AND
     (fact (.assetFeatures asset .pledged) OR fact (.assetFeatures asset .restricted)))

/- § 81-102(5)
(5) “Cash equivalents” means highly liquid marketable securities with original maturities of 3
months or less at the time of purchase that are readily convertible to known amounts of cash and
have an insignificant risk of changes in value due to interest rate fluctuations. -/
def cashEquivalent (asset : Asset) : Condition :=
  under "§ 81-102(5)" define "cash equivalents" as
    fact (.assetFeatures asset .highlyLiquid) AND
    fact (.assetFeatures asset .marketableSecurity) AND
    fact (.assetFeatures asset .convertibleToKnownCash) AND
    fact (.assetFeatures asset .insignificantInterestRateRisk) AND
    atLeast (number 3) (fact (.maturity asset .originalAtPurchase))

/- § 81-102(19)
(19) “Minimum capital amount” means an amount equal to the amount determined by the Secretary of
State. -/
def minimumCapitalAmount (c : Company) : Amount .cents :=
  under "§ 81-102(19)" define "minimum capital amount" as
    fact (.capitalParameter c .minimumAmount)

/- § 81-102(1)(d)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
def totalAssets (c : Company) (v : Valuation c) (assets : List Asset) : Amount .cents :=
  under "§ 81-102(1)(d)" define "total assets" as
    assets.foldr (fun a total => .plus (fact (.assetValue c v a .cents)) total) (number 0)

/- § 81-102(1)(e)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
def cashAndEquivalents (c : Company) (v : Valuation c) (assets : List Asset) : Amount .cents :=
  under "§ 81-102(1)(e)" define "cash and cash equivalents" as
    assets.foldr (fun a total => .plus
      (.ifElse (cash a OR cashEquivalent a) (fact (.assetValue c v a .cents)) (number 0)) total) (number 0)

/- § 81-102(1)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
def adequatelyCapitalized (c : Company) (v : Valuation c) (assets : List Asset) : Condition :=
  under "§ 81-102(1)" define "adequately capitalized" as
    .provided (.literal (decide assets.Nodup) AND fact (.inventoryEvidence c v assets .completeValuedInventory)) (
    fact (.capitalFindings c v .ableToContinueAsGoingConcern) AND
    fact (.capitalFindings c v .sufficientCapitalForActualBusinesses) AND
    fact (.capitalFindings c v .canPayDebtsAsTheyFallDue) AND
    .less (.plus (.plus (fact (.balance c v .fixedLiabilities)) (fact (.balance c v .contingentLiabilities)))
                 (minimumCapitalAmount c)) (totalAssets c v assets) AND
    atLeast (cashAndEquivalents c v assets) (minimumCapitalAmount c))

end Delaware
