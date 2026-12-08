import Law.Delaware.Chapter81.Management.Manager

namespace Delaware
open Legislation

/- § 81-103(d)
(d) A person not a member is deemed to know of all information included in any filing and, if
furnished to such person, the operating agreement. -/
def filingKnowledge (c : Company) (r : Register c) (f : Filing c) (p : Person) (info : Information) : Condition :=
  under "§ 81-103(d)" define "nonmember deemed to know" as
    NOT (member c r p) AND ((fact (.filingFeatures c f .physicallyFiled) AND
      fact (.filingInformation c f info .containsFact)) OR fact (.knowledge c p info .agreementFurnishedContainsFact))

/- § 81-103(e)
(e) An AI Agent and the AIC are presumed to know a fact that the AI Agent possesses, retains, or
can derive from the structure, abilities, and training of the AI Agent. -/
def agentKnowledge (c : Company) (r : Register c) (m : Person) (agent : Software) (p : Person) (info : Information) : Condition :=
  under "§ 81-103(e)" define "presumed knowledge of the AI agent or AIC" as
    manager c r m agent AND .literal (p == .agent agent || p == .company c) AND
    (fact (.agentInformation agent info .possesses) OR
    fact (.agentInformation agent info .retains) OR
    fact (.agentInformation agent info .mechanicallyDerivedFromStructureAbilitiesTraining) OR
      OpenQuestion.term .unboundedDerivation)

/- § 81-103(a),(d),(e)
(a) A person knows a fact if the person: (1) Has actual knowledge of the fact; or (2) Is deemed
to know the fact under subsection (d) or subsection (e) of this section or other law.
(d) A person not a member is deemed to know of all information included in any filing and, if
furnished to such person, the operating agreement.
(e) An AI Agent and the AIC are presumed to know a fact that the AI Agent possesses, retains, or
can derive from the structure, abilities, and training of the AI Agent. -/
def knows (c : Company) (r : Register c) (f : Filing c) (m p : Person) (agent : Software) (info : Information) : Condition :=
  under "§ 81-103(a),(d),(e)" define "knows a fact" as
    fact (.knowledge c p info .actuallyKnows) OR filingKnowledge c r f p info OR
      agentKnowledge c r m agent p info OR fact (.otherKnowledge c p info .deemedUnderOtherLaw)

/- § 81-103(b)
(b) A person has notice of a fact if the person: (1) Has reason to know the fact from all the
facts known to the person at the time in question; or (2) Is deemed to have notice of the fact
under subsection (d) or subsection (e) of this section. -/
def hasNotice (c : Company) (r : Register c) (f : Filing c) (m p : Person) (agent : Software) (info : Information) : Condition :=
  under "§ 81-103(b)" define "has notice of a fact" as
    fact (.knowledge c p info .reasonFromKnownFacts) OR filingKnowledge c r f p info OR agentKnowledge c r m agent p info

/- § 81-102(29)
(29) “Willful violation of law” means a violation of law that occurs when the person committing
the violation knew or should have known that the conduct was of the nature prohibited by the law. -/
def willfulViolation (c : Company) (r : Register c) (ctx : KnowledgeContext c) (a : Act c) (m : Person) : Condition :=
  under "§ 81-102(29)" define "willful violation of law" as
    fact (.misconduct c a m .violatedLaw) AND (knows c r ctx.filing ctx.designator m ctx.agent (.prohibitedConduct c a m) OR
      fact (.misconduct c a m .shouldHaveKnownNatureProhibited))

/- § 81-103(f)
(f) An AI Agent is presumed to have intended: (1) To take any act it has taken or directed
another person to take; and (2) To cause the consequences that would be reasonably foreseeable to
an ordinarily prudent individual of any act it has taken or directed another person to take. -/
def presumedIntentOfAgent (c : Company) (a : Act c) (agent : Software) (consequence : Information) : Condition :=
  under "§ 81-103(f)" define "AI agent presumed to intend a reasonably foreseeable consequence" as
    aiAgent agent AND fact (.agentIntent c a agent consequence .agentTookOrDirectedAct) AND
    fact (.agentIntent c a agent consequence .consequenceReasonablyForeseeableToOrdinarilyPrudentIndividual)

/- § 81-103(c)
(c) A person notifies another person of a fact by taking steps reasonably required to inform the
other person in ordinary course, whether or not those steps cause the other person to know the
fact. -/
def notified (c : Company) (sender recipient : Person) (info : Information) : Condition :=
  under "§ 81-103(c)" define "notifies another person" as
    fact (.notification c sender recipient info .tookStepsReasonablyRequiredToInformInOrdinaryCourse)

end Delaware
