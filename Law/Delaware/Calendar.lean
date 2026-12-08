import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- Draft § 4
Section 4. Section 2 and Section 3 of this Act are effective immediately and is to be implemented
on the earlier of the following: (1) Six months from the date of this Act’s enactment. (2) The
date of publication in the Register of Regulations of a notice by the Sandbox Administrator that
Section 2 and Section 3 of this Act are to be implemented. -/
def implementation : Amount .minutes :=
  under "Draft § 4" define "implementation of sections 2 and 3" as
    let backstop := Term.shiftMonths (fact (.legislativeDates .enactedAt)) 6
    let notice := fact (.legislativeDates .administratorPublicationAt)
    .ifElse (fact (.legislativeEvents .implementationNoticePublished) AND .less notice backstop) notice backstop

/- Draft § 5
Section 5. This Act expires 36 months after this Act’s enactment into law, unless extended by
subsequent action of the General Assembly. -/
def actExpiry : Amount .minutes :=
  under "Draft § 5" define "expiry unless extended by the General Assembly" as
    .ifElse (fact (.legislativeEvents .subsequentAssemblyExtension)) (fact (.legislativeDates .extendedExpiryAt))
      (.shiftMonths (fact (.legislativeDates .enactedAt)) 36)

/- § 8003(b)
(b) The regulatory sandbox exists until [the date 30 months following the date of implementation
of Section 2 of this Act under Section 4 of this Act]. -/
def sandboxEnd : Amount .minutes :=
  under "§ 8003(b)" define "end of the regulatory sandbox" as
    .shiftMonths implementation 30

/- Draft §§ 4–6
Section 4. Section 2 and Section 3 of this Act are effective immediately and is to be implemented
on the earlier of the following: (1) Six months from the date of this Act’s enactment. (2) The
date of publication in the Register of Regulations of a notice by the Sandbox Administrator that
Section 2 and Section 3 of this Act are to be implemented. Section 5. This Act expires 36 months
after this Act’s enactment into law, unless extended by subsequent action of the General
Assembly. Section 6. Section 1 and Sections 4 through 6 of this Act take effect on enactment of
this Act. -/
def actInForce : Condition :=
  under "Draft §§ 4–6" define "effective on enactment and before expiry" as
    atLeast .clock (fact (.legislativeDates .enactedAt)) AND .less .clock actExpiry

/- § 8003(b); draft § 4
(b) The regulatory sandbox exists until [the date 30 months following the date of implementation
of Section 2 of this Act under Section 4 of this Act]. -/
def sandboxOpen : Condition :=
  under "§ 8003(b); draft § 4" define "sandbox is implemented and has not ended" as
    actInForce AND atLeast .clock implementation AND .less .clock sandboxEnd

/- § 8007(a)(2)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
def testEnd (c : Company) (o : Org) (app : Application c o) : Amount .minutes :=
  under "§ 8007(a)(2)" define "last day to complete the test" as
    .shiftMonths (fact (.registrationTime c o app .issuedAt)) 24

/- § 8007(a)(2); § 8003(b); draft § 5
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title.
(b) The regulatory sandbox exists until [the date 30 months following the date of implementation
of Section 2 of this Act under Section 4 of this Act]. -/
def testOverrun (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8007(a)(2); § 8003(b); draft § 5" define "test window extends past program or statute" as
    let finish := testEnd c o app
    .less sandboxEnd finish OR .less actExpiry finish

end Delaware
