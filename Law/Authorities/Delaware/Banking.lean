import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 8 Del. C. § 126
(a) No corporation organized under this chapter shall possess the power of issuing bills, notes,
or other evidences of debt for circulation as money, or the power of carrying on the business of
receiving deposits of money.
(b) Corporations organized under this chapter to buy, sell and otherwise deal in notes, open
accounts and other similar evidences of debt, or to loan money and to take notes, open accounts
and other similar evidences of debt as collateral security therefor, shall not be deemed to be
engaging in the business of banking. -/
def bankingBusiness (c : Company) (a : Act c) : Condition :=
  under "8 Del. C. § 126" define "business of banking" as
    fact (.bankActivity c a .issuesDebtForCirculationAsMoney) OR
    fact (.bankActivity c a .receivesDepositsOfMoney)

/- 8 Del. C. § 126(b)
(b) Corporations organized under this chapter to buy, sell and otherwise deal in notes, open
accounts and other similar evidences of debt, or to loan money and to take notes, open accounts
and other similar evidences of debt as collateral security therefor, shall not be deemed to be
engaging in the business of banking. -/
def dealingAlone (c : Company) (a : Act c) : Condition :=
  under "8 Del. C. § 126(b)" define "dealing in debt or lending against it, without exercising a banking power" as
    (fact (.bankActivity c a .dealsInNotesOrAccounts) OR
    fact (.bankActivity c a .lendsAgainstNotesOrAccounts)) AND NOT (bankingBusiness c a)

end Delaware
