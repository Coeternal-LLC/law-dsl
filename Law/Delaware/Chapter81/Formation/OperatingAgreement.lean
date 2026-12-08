import Law.Delaware.Chapter81.Management.Manager

namespace Delaware
open Legislation

/- § 81-205
§ 81-205. Operating agreement; scope, function, and limitations. (a) Except as provided in
subsections (c) and (d) of this section, the operating agreement governs: (1) Relations between
the member and the AIC; (2) The rights and duties of the member; and (3) The means and conditions
for amending the operating agreement. (b) If the operating agreement does not address a matter,
this chapter governs the matter. (c) The operating agreement must summarize the structure,
abilities, and training of the AI agent. The member may change the structure, abilities, and
training of the AI agent without amending the operating agreement unless the summary in the
operating agreement would be incorrect. (d) An operating agreement may not: (1) Authorize the AIC
to have more than 1 member; (2) Vary the statement of purpose; (3) Vary the governing law
applicable under § 81-104 of this title; (4) Vary any requirement, procedure, or provision of §
81-301 of this title; (5) Vary an AIC’s capacity under § 81-204 of this title to sue and be sued
in the AIC’s own name; (6) Vary any requirement, procedure, or other provision of this chapter
pertaining to: a. Registered agents; b. The Secretary of State; or c. The Court of Chancery; (7)
Relieve a person from liability for conduct involving bad faith, willful or intentional
misconduct, or willful violation of law; (8) Vary the grounds for dissolution specified in §§
81-601(a)(3) or (a)(4) of this title; (9) Vary the requirement to wind up the AIC’s activities
and affairs as specified in § 81-602 of this title; (10) Restrict the right of the member to
maintain an action under §§ 81-702 or 81-703 of this title; or (11) Restrict the rights under
this chapter of a person other than a member or manager. -/
def agreementControls (c : Company) (matter : AgreementMatter) : Condition :=
  under "§ 81-205" define "operating agreement governs this matter" as
    fact (.agreementAddresses c matter .hasTerm) AND .literal (match matter with
    | .memberRelations | .memberRightsAndDuties | .amendmentProcedure => true
    | _ => false)

/- § 81-207(c)
(c) If a filing contains a provision that would be ineffective under § 81-205(c) of this title if
contained in the operating agreement, the provision is ineffective. -/
def ineffectiveFilingTerm (c : Company) (_filing : Filing c) : Condition :=
  under "§ 81-207(c)" define "ineffectiveness by cross-reference" as
    OpenQuestion.term .agreementReference

/- § 81-207(d)(1) “the member, any former member, and the manager”.
§ 81-502(b) “the transferor ceases to be the member and the transferee becomes
the member.” Replay each acquisition as of its own date. An unexecuted transfer
in the register supplies no former-member status. -/
def heldMembership (c : Company) (r : Register c) (p : Person) : Condition :=
  under "§§ 81-401(b), 81-502(b), 81-207(d)" define "is or was a member" as
    let original := formed c r.formation AND .literal (p == .organization r.formation.founder)
    let start := (fun candidate => formed c r.formation AND
      Term.literal (candidate == Person.organization r.formation.founder), original)
    let (_, acquired) := r.changes.foldl (fun (state : (Person → Condition) × Condition) ev =>
      let (holders, earlier) := state
      let gained := match ev with
        | .cessation .. => Term.literal false
        | .transfer time seller buyer instrument =>
          .literal (p == buyer) AND atLeast .clock (number time.minute) AND
          .atTime time (holders seller AND transferRequirements c seller buyer instrument)
      (applyChange holders ev, earlier OR gained)) start
    .provided (completeRegister c r) acquired

/- § 81-207(d)(1) “The operating agreement prevails as to the member, any former
member, and the manager”. Possible designators come from the same complete title
history, and the current manager must have been designated by the current member. -/
def agreementInsider (c : Company) (r : Register c) (p : Person) : Condition :=
  under "§ 81-207(d)(1)" define "member, former member, or manager" as
    heldMembership c r p OR (match p with
      | .agent agent =>
        let candidates := .organization r.formation.founder :: r.changes.filterMap (fun
          | .transfer _ _ buyer _ => some buyer
          | .cessation .. => none)
        .provided (completeRegister c r) (alternatives (candidates.map fun m => manager c r m agent))
      | _ => .literal false)

/- § 81-207(d)
(d) Subject to subsection (c) of this section, if a filing conflicts with a provision of the
operating agreement: (1) The operating agreement prevails as to the member, any former member,
and the manager; and (2) The filing prevails as to other persons to the extent they reasonably
rely on the filing. -/
def outsiderMayRely (c : Company) (r : Register c) (f : Filing c) (p : Person) : Condition :=
  under "§ 81-207(d)" define "filing prevails to extent of reasonable reliance, subject to subsection (c)" as
    NOT (agreementInsider c r p) AND fact (.agreementConflict c f p .conflictsWithAgreement) AND
    fact (.agreementConflict c f p .reasonablyReliedOnFiledTerm) AND NOT (ineffectiveFilingTerm c f)

/- § 81-206(a),(b)
(a) The AIC, the AI agent, and the member are bound by the operating agreement, whether or not
the AIC, the AI agent, or the member has signed the operating agreement.
(b) The AIC and the member may enforce the operating agreement, whether or not the AIC or the
member has signed the operating agreement. -/
def memberBoundByAgreement (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-206(a),(b)" when
    actInForce AND (member c r m)
  yields .countsAs forAct ⟨c, .person m, .public, .boundByOperatingAgreement⟩

/- § 81-206(a),(b)
(a) The AIC, the AI agent, and the member are bound by the operating agreement, whether or not
the AIC, the AI agent, or the member has signed the operating agreement.
(b) The AIC and the member may enforce the operating agreement, whether or not the AIC or the
member has signed the operating agreement. -/
def companyBoundByAgreement (c : Company) (r : Register c) : Norm :=
  provision "§ 81-206(a),(b)" when
    actInForce AND (formed c r.formation)
  yields .countsAs forAct ⟨c, .person (.company c), .public, .boundByOperatingAgreement⟩

/- § 81-206(a),(b)
(a) The AIC, the AI agent, and the member are bound by the operating agreement, whether or not
the AIC, the AI agent, or the member has signed the operating agreement.
(b) The AIC and the member may enforce the operating agreement, whether or not the AIC or the
member has signed the operating agreement. -/
def memberEnforcesAgreement (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-206(a),(b)" when
    actInForce AND (member c r m)
  yields .may forAct ⟨c, .person m, .public, .enforceOperatingAgreement⟩

/- § 81-205(c)
(c) The operating agreement must summarize the structure, abilities, and training of the AI
agent. The member may change the structure, abilities, and training of the AI agent without
amending the operating agreement unless the summary in the operating agreement would be
incorrect. -/
def requiredAgentSummary (c : Company) (r : Register c) (agent : Software) : Condition :=
  under "§ 81-205(c)" define "agent summary in operating agreement" as
    fact (.agreementChange c r agent .describesStructure) AND
    fact (.agreementChange c r agent .describesAbilities) AND
    fact (.agreementChange c r agent .describesTraining)

/- § 81-205(c)
(c) The operating agreement must summarize the structure, abilities, and training of the AI
agent. The member may change the structure, abilities, and training of the AI agent without
amending the operating agreement unless the summary in the operating agreement would be
incorrect. -/
def changeAgentWithoutAmendingAgreement (c : Company) (r : Register c) (m : Person) (agent : Software) : Norm :=
  provision "§ 81-205(c)" when
    actInForce AND (member c r m AND NOT (fact (.agreementChange c r agent .summaryWouldBeIncorrect)))
  yields .may forAct ⟨c, .person m, .person (.company c), .changeStructureAbilitiesOrTrainingWithoutAmendment⟩

/- § 81-206(a)
(a) The AIC, the AI agent, and the member are bound by the operating agreement, whether or not
the AIC, the AI agent, or the member has signed the operating agreement. -/
def agentBound (c : Company) (r : Register c) (m : Person) (agent : Software) : Norm :=
  provision "§ 81-206(a)" when
    actInForce AND (manager c r m agent)
  yields .countsAs forAct ⟨c, .person (.agent agent), .person (.company c), .boundByOperatingAgreement⟩

/- § 81-206(b)
(b) The AIC and the member may enforce the operating agreement, whether or not the AIC or the
member has signed the operating agreement. -/
def companyEnforcesAgreement (c : Company) (f : Formation c) : Norm :=
  provision "§ 81-206(b)" when
    actInForce AND (formed c f)
  yields .may forAct ⟨c, .person (.company c), .public, .enforceOperatingAgreement⟩

/- § 81-206(c)
(c) A person intending to become the member may agree to a preformation agreement establishing
terms that will become the operating agreement when the AIC is formed. -/
def preformationAgreement (c : Company) (f : Formation c) (p : Person) : Norm :=
  provision "§ 81-206(c)" when
    actInForce AND (formed c f AND fact (.preformationTerms c p .agreedBeforeFormation) AND
      fact (.preformationTerms c p .intendedToBecomeMember))
  yields .countsAs forAct ⟨c, .person (.company c), .person p, .preformationTermsBecomeOperatingAgreement⟩

/- § 81-207(b)
(b) The operating agreement governs the obligations of an AIC and the AIC’s member to a former
member. Subject only to a court order to effectuate a charging order under § 81-503 of this
title, an amendment to the operating agreement made after a person is no longer a member: (1) Is
effective with regard to any debt, obligation, or other liability of the AIC or the AIC’s current
member; and (2) Is not effective to the extent the amendment imposes a new debt, obligation, or
other liability on the AIC’s former member. -/
def formerMemberProtected (c : Company) (r : Register c) (s : Suit c) (former : Person) : Condition :=
  under "§ 81-207(b)" define "ineffectiveness of newly imposed liability on former member" as
    let atAmendment := fact (.agreementAmendmentTime c s former .amendedAt)
    atLeast .clock atAmendment AND .asOf atAmendment
      (heldMembership c r former AND NOT (member c r former)) AND
    fact (.formerAgreement c s former .imposesNewLiabilityOnFormer) AND NOT (fact (.formerAgreement c s former .effectuatesCourtChargingOrder))

end Delaware
