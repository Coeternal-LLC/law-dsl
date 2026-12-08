import Law.Delaware.Chapter81.Formation.Certificate

namespace Delaware
open Legislation

/- § 8001(8)
(8)a. “Entity” means a corporation, business trust, statutory trust, estate, trust, partnership,
limited liability company, association, joint venture, government or governmental subdivision,
agency, or instrumentality, or any other legal or commercial entity. b. “Entity” includes a
protected, registered, or other series, however denominated, of a legal or commercial entity
under paragraph (8)a. of this section if the series is established under law that limits, or
limits if conditions specified under law are satisfied, the ability of a creditor of the legal or
commercial entity under paragraph (8)a. of this section or of any other series of the legal or
commercial entity under paragraph (8)a. of this section to satisfy a claim from assets of the
series. c. “Entity” does not include an individual. -/
def entity (o : Org) : Condition :=
  under "§ 8001(8)" define "entity for the regulatory sandbox" as
    fact (.sandboxEntity o .corporation) OR
    fact (.sandboxEntity o .businessTrust) OR
    fact (.sandboxEntity o .statutoryTrust) OR
    fact (.sandboxEntity o .estate) OR
    fact (.sandboxEntity o .trust) OR
    fact (.sandboxEntity o .partnership) OR
    fact (.sandboxEntity o .limitedLiabilityCompany) OR
    fact (.sandboxEntity o .association) OR
    fact (.sandboxEntity o .jointVenture) OR
    fact (.sandboxEntity o .government) OR
    fact (.sandboxEntity o .otherLegalOrCommercialEntity) OR
    fact (.sandboxEntity o .seriesEstablishedUnderCreditorLimitingLaw)

/- § 8001(8); § 81-203(b)
(8)a. “Entity” means a corporation, business trust, statutory trust, estate, trust, partnership,
limited liability company, association, joint venture, government or governmental subdivision,
agency, or instrumentality, or any other legal or commercial entity. b. “Entity” includes a
protected, registered, or other series, however denominated, of a legal or commercial entity
under paragraph (8)a. of this section if the series is established under law that limits, or
limits if conditions specified under law are satisfied, the ability of a creditor of the legal or
commercial entity under paragraph (8)a. of this section or of any other series of the legal or
commercial entity under paragraph (8)a. of this section to satisfy a claim from assets of the
series. c. “Entity” does not include an individual.
(b) An AIC is an entity distinct from the AIC’s member. -/
def sandboxEntityRef (candidate : EntityRef) : Condition :=
  under "§ 8001(8)" define "entity, excluding an individual" as
    match candidate with
    | .organization o => delawareCorporation o OR delawareLLC o OR delawareLP o OR delawareTrust o OR entity o
    | .company c f => formed c f

/- § 8001(9)
(9) “Innovation” means the use of an AI agent to conduct business, in a novel manner to provide a
benefit or otherwise to a counterparty or the public at large. -/
def innovation (c : Company) (a : Act c) (agent : Software) : Condition :=
  under "§ 8001(9)" define "innovation" as
    aiAgent agent AND fact (.innovation c a agent .conductsBusiness) AND
    fact (.innovation c a agent .novelManner) AND
    fact (.innovation c a agent .providesBenefitOrOtherwiseToCounterpartyOrPublic)

/- § 8001(5)
(5) “Applicable agency” means a department or agency of this State established by law to regulate
certain types of business activity in this State and entities engaged in those types of business
activity, which may be affected by the decision to admit an eligible sandbox applicant into the
regulatory sandbox. -/
def applicableAgency (c : Company) (o : Org) (app : Application c o) (agency : Agency) : Condition :=
  under "§ 8001(5)" define "applicable agency" as
    fact (.applicableAgency c o app agency .delawareDepartmentOrAgencyEstablishedByLaw) AND
    fact (.applicableAgency c o app agency .regulatesBusinessTypeAndEntities) AND
    fact (.applicableAgency c o app agency .mayBeAffected)

/- § 8001(2)
(2) “Artificial intelligence” or “AI” means a machine-based system that does all of the
following: a. For a given set of human-defined objectives, make predictions, recommendations, or
decisions influencing real or virtual environments. b. Uses machine-based and human-based inputs
to do all of the following: 1. Perceive real and virtual environments. 2. Abstract perceptions of
real and virtual environments into models through analysis in an automated manner. 3. Use model
inference to formulate options for information or action. -/
def artificialIntelligence (agent : Software) : Condition :=
  under "§ 8001(2)" define "artificial intelligence" as
    fact (.artificialIntelligence agent .machineBased) AND
    fact (.artificialIntelligence agent .humanDefinedObjectives) AND
    fact (.artificialIntelligence agent .predictionsRecommendationsOrDecisionsInfluenceEnvironment) AND
    fact (.artificialIntelligence agent .machineAndHumanInputs) AND
    fact (.artificialIntelligence agent .perceivesRealAndVirtualEnvironments) AND
    fact (.artificialIntelligence agent .automaticallyAbstractsPerceptionsIntoModels) AND
    fact (.artificialIntelligence agent .usesModelInferenceToFormulateOptions)

end Delaware
