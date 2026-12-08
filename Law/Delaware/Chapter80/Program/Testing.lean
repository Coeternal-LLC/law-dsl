import Law.Delaware.Chapter80.Transactions

namespace Delaware
open Legislation

/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
def formAIC (c : Company) (r : Register c) : Norm :=
  provision "§ 8007(a)" when
    actInForce AND (participant c r)
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .state, .formAIC⟩

/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
def completeTestWithin24Months (c : Company) (r : Register c) : Norm :=
  { (provision "§ 8007(a)" when
    actInForce AND (participant c r)
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .state, .completeTestWithin24Months⟩) with schedule := .byTime (testEnd c r.formation.founder r.formation.application) }

/- § 8007(a)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
def complyWithAllNonexemptLaws (c : Company) (r : Register c) : Norm :=
  provision "§ 8007(a)" when
    actInForce AND (participant c r)
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .state, .complyWithAllNonexemptLaws⟩

/- § 8007(b)
(b) An innovation tested within the regulatory sandbox may only be tested with a counterparty. -/
def testWithCounterparty (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8007(b)" when
    actInForce AND (sandboxOpen AND counterparty c r party d AND authorizedInnovation c r party d AND
      atLeast (testEnd c r.formation.founder r.formation.application) .clock AND NOT (fact (.ending c r.formation.founder r.formation.application .administratorSuspendedOrRevoked) OR
      fact (.ending c r.formation.founder r.formation.application .committeeSuspendedOrRevoked)))
  yields .may forAct ⟨c, .person (.company c), .person party.person, .testWithCounterparty d⟩

end Delaware
