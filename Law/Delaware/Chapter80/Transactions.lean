import Law.Delaware.Chapter80.Program.Definitions
import Law.Delaware.Chapter80.Program.Participants
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 8001(6)
(6) “Counterparty” means an entity that enters into transactions with a sandbox-authorized AIC
that is being tested by a sandbox participant. -/
def counterparty (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Condition :=
  under "§ 8001(6)" define "counterparty" as
    sandboxEntityRef party AND participant c r AND formed c r.formation AND
    fact (.transactionFacts c party d .enteredWithCompany) AND
    fact (.testRecord c r.formation.founder r.formation.application party d .namedOrganizationOperatesTest)

/- § 8001(9) “Innovation” means the use of an AI agent to conduct business, in a novel manner
to provide a benefit or otherwise to a counterparty or the public at large.
§ 8008(c)(2) “an innovation that is authorized under this chapter”. -/
def authorizedInnovation (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Condition :=
  under "§§ 8001(9), 8006(f), 8008(c)" define "authorized innovation in this transaction" as
    participant c r AND innovation c d.activity d.agent AND
    fact (.testRecord c r.formation.founder r.formation.application party d .approvalOrderDescribesThisActivityAndSystem)

/- § 8008(a)
(a) Before interacting with a counterparty, a sandbox-authorized AIC shall disclose all of the
following to the counterparty: (1) The name and contact information of the sandbox participant.
(2) The sandbox participant’s registration number provided by the Sandbox Administrator under §
8006(f) of this title. (3) That the innovation is authorized under this chapter and that, solely
in connection with a transaction involving the innovation, the sandbox participant and
sandbox-authorized AIC have the protections or liability shields under Chapter 81 of this title.
(4) That the State of Delaware does not endorse or recommend the innovation. (5) That the test of
the innovation is temporary and will be discontinued at the end of the regulatory sandbox period,
including the exact expected end date of the regulatory sandbox period, or that the test may be
discontinued sooner under § 8009 of this title. (6) That the counterparty may contact the Sandbox
Administrator or, if related to a violation of law or a consumer protection matter, the Attorney
General, to file a complaint regarding the innovation being tested or the conduct of the AIC. The
sandbox participant shall provide the counterparty with the contact information for the Sandbox
Administrator and the Attorney General. (7) That, by entering into a transaction with the
sandbox-authorized AIC involving an innovation that is authorized under this chapter after having
received the disclosure required under this subsection, the counterparty is deemed to have
consented to personal jurisdiction in this State for the purpose of a dispute arising out of or
in connection with the transaction and is deemed to have agreed that the Court of Chancery is the
exclusive forum for the resolution of the dispute. -/
def requiredDisclosures (c : Company) (party : EntityRef) (d : Deal c) : Condition :=
  under "§ 8008(a)" define "all disclosures to this counterparty for this transaction" as
    fact (.disclosure c party d .participantNameAndContact) AND
    fact (.disclosure c party d .registrationNumber) AND
    fact (.disclosure c party d .authorizationAndLimitedShields) AND
    fact (.disclosure c party d .stateDoesNotEndorse) AND
    fact (.disclosure c party d .temporaryAndEndDateOrEarlierStop) AND
    fact (.disclosure c party d .complaintRoutesAndContactDetails) AND
    fact (.disclosure c party d .jurisdictionAndForumConsequence)

/- § 8008(c)(1)
(c)(1) By entering into a transaction with the sandbox-authorized AIC involving an innovation
that is authorized under this chapter after having received the disclosure required under
subsection (a) of this section, the counterparty is deemed to have consented to personal
jurisdiction in this State for the purpose of a dispute arising out of or in connection with the
transaction, and is deemed to have agreed that the Court of Chancery is the exclusive forum for
the resolution of the dispute. (2) By entering into a transaction involving an innovation that is
authorized under this chapter, the sandbox- authorized AIC is deemed to have agreed that the
Court of Chancery is the exclusive forum for the resolution of a dispute arising out of or in
connection with the transaction. (3) The Court of Chancery has exclusive jurisdiction to hear and
determine a dispute arising out of or in connection with a transaction involving an innovation
that is authorized under this chapter. -/
def transactionConsent (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Condition :=
  under "§ 8008(c)(1)" define "deemed consent to jurisdiction and exclusive forum for this transaction" as
    counterparty c r party d AND authorizedInnovation c r party d AND
    requiredDisclosures c party d AND .less (fact (.dealTime c party d .receivedDisclosures)) (fact (.dealTime c party d .enteredTransaction))

/- § 8008(c)(1)
(c)(1) By entering into a transaction with the sandbox-authorized AIC involving an innovation
that is authorized under this chapter after having received the disclosure required under
subsection (a) of this section, the counterparty is deemed to have consented to personal
jurisdiction in this State for the purpose of a dispute arising out of or in connection with the
transaction, and is deemed to have agreed that the Court of Chancery is the exclusive forum for
the resolution of the dispute. (2) By entering into a transaction involving an innovation that is
authorized under this chapter, the sandbox- authorized AIC is deemed to have agreed that the
Court of Chancery is the exclusive forum for the resolution of a dispute arising out of or in
connection with the transaction. (3) The Court of Chancery has exclusive jurisdiction to hear and
determine a dispute arising out of or in connection with a transaction involving an innovation
that is authorized under this chapter. -/
def chanceryForum (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8008(c)(1)" when
    actInForce AND (transactionConsent c r party d)
  yields .countsAs forAct ⟨c, .person party.person, .chancery, .consentToExclusiveTransactionForum d⟩

/- § 8008(a) “Before interacting with a counterparty, a sandbox-authorized AIC shall disclose
all of the following to the counterparty”. A projected interaction creates the duty before
the later transaction needed to establish deemed consent. -/
def discloseBeforeInteraction (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8008(a)" when
    sandboxOpen AND participant c r AND sandboxEntityRef party AND fact (.transactionFacts c party d .intendedInteraction)
  yields .must forAct ⟨c, .person (.company c), .person party.person, .discloseBeforeInteraction d⟩

/- § 8008(b) “The Sandbox Committee shall notify the sandbox participant of the additional
disclosures required under this subsection”. -/
def notifyAdditionalDisclosures (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8008(b)" when
    sandboxOpen AND participant c r AND
    fact (.extraDisclosureOrder c r.formation.founder r.formation.application party d .orderDirectsAdditionalDisclosure)
  yields .must forAct ⟨c, .committee, .person (.organization r.formation.founder), .notifyOfAdditionalDisclosures d⟩

/- § 8008(b) “The Sandbox Committee may require that a sandbox participant must make additional
disclosures to a counterparty”. -/
def makeAdditionalDisclosures (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8008(b)" when
    (notifyAdditionalDisclosures c r party d).condition AND sandboxEntityRef party
  yields .must forAct ⟨c, .person (.organization r.formation.founder), .person party.person, .makeAdditionalDisclosures d⟩

/- § 8008(c)(2) “By entering into a transaction involving an innovation that is authorized under
this chapter, the sandbox-authorized AIC is deemed to have agreed that the Court of Chancery is
the exclusive forum for the resolution of a dispute arising out of or in connection with the
transaction.” -/
def companyTransactionForum (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) : Norm :=
  provision "§ 8008(c)(2)" when
    actInForce AND authorizedInnovation c r party d AND fact (.transactionFacts c party d .enteredWithCompany)
  yields .countsAs forAct ⟨c, .person (.company c), .chancery, .consentToExclusiveTransactionForum d⟩

/- § 8008(c)(3) “The Court of Chancery has exclusive jurisdiction to hear and determine a dispute
arising out of or in connection with a transaction involving an innovation that is authorized
under this chapter.” -/
def exclusiveTransactionJurisdiction (c : Company) (r : Register c) (party : EntityRef) (d : Deal c) (s : Suit c) : Norm :=
  provision "§ 8008(c)(3)" when
    (companyTransactionForum c r party d).condition AND fact (.transactionDispute c d s .arisesFromOrConnectedWithTransaction)
  yields .empowered forAct ⟨c, .chancery, .person (.company c), .hearTransactionDisputeExclusively d s⟩

end Delaware
