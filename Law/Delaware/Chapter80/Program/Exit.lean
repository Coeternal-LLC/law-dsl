import Law.Authorities.Delaware.ConsumerProtection
import Law.Delaware.Chapter80.Program.Participants
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 8009(e)(1)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
def groundsToSuspend (c : Company) (a : Act c) : Condition :=
  under "§ 8009(e)(1)" define "reasonable grounds for emergency suspension or revocation" as
    fact (.adminBelief c a .reasonableGroundsToBelieveConduct) AND fact (.sandboxGrounds c a .engagedEngagingOrAboutToEngage) AND
    (fact (.sandboxGrounds c a .chapter80Or81Violation) OR
    fact (.sandboxGrounds c a .delawareOrFederalCrime) OR
    fact (.sandboxGrounds c a .contraryToPublicPolicy) OR
    fact (.sandboxGrounds c a .harmfulToStateOrResidents) OR
    fact (.sandboxGrounds c a .outsidePurpose) OR
    fact (.sandboxGrounds c a .outsideApprovedApplication) OR deceptiveTradePractice c a OR
      (fact (.consumerPractice c a .unfairPractice) AND unlawfulConsumerPractice c a))

/- § 8009(e)(1)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
def suspendParticipation (c : Company) (r : Register c) (a : Act c) : Norm :=
  provision "§ 8009(e)(1)" when
    actInForce AND (participant c r AND groundsToSuspend c a)
  yields .empowered forAct ⟨c, .administrator, .person (.organization r.formation.founder), .suspendOrRevokeAndOrderDissolution a⟩

/- § 8009(a)
(a) of this section, the sandbox participant’s regulatory sandbox period terminates at the end of
the sandbox participant’s regulatory sandbox period and the sandbox participant must immediately
cease offering an innovation. -/
def endNotice (c : Company) (r : Register c) : Norm :=
  provision "§ 8009(a)" when
    actInForce AND (participant c r)
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .giveNoticeAtLeast30DaysBeforeEnd⟩

/- § 8009(b)
(b) If the Sandbox Administrator does not receive the notification from the sandbox participant
under subsection -/
def ceaseWithoutNotice (c : Company) (r : Register c) : Norm :=
  provision "§ 8009(b)" when
    actInForce AND ((let f := r.formation; participant c r AND NOT (fact (.ending c f.founder f.application .administratorReceivedTimelyExitNotice)) AND
      atLeast .clock (testEnd c f.founder f.application)))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .public, .immediatelyCeaseOffering⟩

/- § 8009(c)
(c) If a sandbox participant’s test includes offering an innovation that requires ongoing duties,
the sandbox participant must continue to fulfill those duties or arrange for another person to
fulfill those duties after the date the sandbox participant’s regulatory sandbox period ends. -/
def continueObligations (c : Company) (r : Register c) : Norm :=
  provision "§ 8009(c)" when
    actInForce AND ((let f := r.formation; participant c r AND fact (.ending c f.founder f.application .innovationRequiresOngoingDuties)))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .public, .continueOrArrangePerformanceAfterEnd⟩

/- § 8009(d)
(d) A sandbox participant may voluntarily end the sandbox participant’s participation in the
regulatory sandbox, consistent with the sandbox participant’s plan submitted as part of the
application process under § 8005 of this title and subject to any additional requirements imposed
by the Sandbox Committee. The sandbox participant shall notify the Sandbox Administrator
immediately following the sandbox participant’s decision to voluntarily end the sandbox
participant’s participation in the regulatory sandbox. -/
def notifyVoluntaryEnd (c : Company) (r : Register c) : Norm :=
  provision "§ 8009(d)" when
    actInForce AND ((let f := r.formation; participant c r AND fact (.ending c f.founder f.application .voluntaryDecision)))
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .administrator, .notifyImmediatelyOfVoluntaryEnd⟩

/- § 8009(e)(2)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
def appealSuspension (c : Company) (r : Register c) : Norm :=
  provision "§ 8009(e)(2)" when
    actInForce AND ((let f := r.formation; participant c r AND fact (.ending c f.founder f.application .administratorSuspendedOrRevoked)))
  yields .may forAct ⟨c, .person (.organization r.formation.founder), .committee, .appealAdministrativeSuspension⟩

/- § 8009(e)(1); § 81-601(a)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox.
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
def dissolutionFromAdministratorAlone (c : Company) (a : Act c) : Condition :=
  under "§ 8009(e)(1); § 81-601(a)" define "whether an administrator order alone dissolves the AIC" as
    groundsToSuspend c a AND OpenQuestion.term .administratorDissolution

end Delaware
