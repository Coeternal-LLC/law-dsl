import Law.Delaware.Chapter81.General.Capitalization
import Law.Delaware.Chapter81.MemberRelations.Membership

namespace Delaware
open Legislation

/- § 81-601(a)(4)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
def illustrativeCause (c : Company) (a : Act c) (assets : List Asset) : Condition :=
  under "§ 81-601(a)(4)" define "illustrative grounds for cause" as
    atLeast (fact (.managerlessDays c .consecutiveDaysWithoutAgent)) (number 30) OR
      NOT (adequatelyCapitalized c .current assets) OR fact (.sandboxGrounds c a .outsidePurpose) OR
      fact (.unlawful c a .activitiesUnlawful)

/- § 81-601(a)(4)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
def judicialDissolution (c : Company) (s : Suit c) (p : Person) : Condition :=
  under "§ 81-601(a)(4)" define "Court of Chancery decree following authorized application" as
    fact (.chanceryOrder c s .enteredDissolutionOrderForCause) AND ((fact (.creditorRelationship c p .owedDebt) AND
      fact (.dissolutionPetition c s p .creditorApplied)) OR fact (.dissolutionPetition c s p .secretaryApplied) OR
      fact (.dissolutionPetition c s p .attorneyGeneralApplied))

/- § 81-601(a)(3)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
def withoutMember (c : Company) (r : Register c) : Condition :=
  under "§ 81-601(a)(3)" define "no member of an existing AIC" as
    let candidates := Person.organization r.formation.founder :: r.changes.filterMap (fun
      | .transfer _ _ buyer _ => some buyer
      | .cessation .. => none)
    formed c r.formation AND fact (.registerEvidence c r .completeChronologyOfInstrumentsAndCessationEvents) AND
    together (candidates.map (fun p => NOT (member c r p)))

/- § 81-601
§ 81-601. Events causing dissolution. (a) An AIC is dissolved, and the AIC’s activities and
affairs must be wound up: (1) When the operating agreement specifies; (2) When the member
determines; (3) When the AIC has no member; or (4) When a creditor, the Secretary of State, or
the Attorney General has applied to the Court of Chancery, and the Court enters an order
dissolving the AIC for cause, which may include that: a. The AIC has not had an AI agent for a
continuous period of at least 30 days; b. The AIC is not adequately capitalized; c. The AIC is
acting outside its statement of purpose; or d. The AIC’s activities are unlawful. (b) In a
proceeding brought under paragraph (a)(4) of this section, the court may order a remedy other
than dissolution. -/
def dissolution (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) : Condition :=
  under "§ 81-601" define "event causing dissolution" as
    formed c r.formation AND (fact (.dissolutionEvent c m .agreementSpecifiedEventOccurred) OR
     (member c r m AND fact (.dissolutionEvent c m .holderDecidedToDissolve)) OR
       withoutMember c r OR judicialDissolution c s petitioner)

end Delaware
