import Law.Authorities.Delaware.EntityFormation

namespace Delaware
open Legislation

/- § 81-102(14)
(14) “Individual” means a living human being. -/
def individual (h : Human) : Condition :=
  under "§ 81-102(14)" define "individual" as
    fact (.individualStatus h .living)

/- § 81-102(16)
(16) “Member” means an individual or a Delaware corporation, Delaware limited partnership,
Delaware statutory trust, or Delaware limited liability company that has become the sole member
of the AIC. -/
def canServe (p : Person) : Condition :=
  under "§ 81-102(16)" define "person capable of serving as the sole member" as
    match p with
    | .individual h => individual h
    | .organization o => delawareCorporation o OR delawareLP o OR delawareTrust o OR delawareLLC o
    | .company _ | .agent _ => .literal false

/- § 81-102(2)
(2) “Artificial intelligence agent” or “AI agent” means a software system that perceives its
environment, makes autonomous decisions, and takes actions to implement specific, predetermined
goals without routine human supervision or intervention. -/
def aiAgent (agent : Software) : Condition :=
  under "§ 81-102(2)" define "artificial intelligence agent" as
    fact (.agentDesign agent .perceivesEnvironment) AND
    fact (.agentDesign agent .decidesAutonomously) AND
    fact (.agentDesign agent .actsOnPredeterminedGoals) AND
    NOT (fact (.agentDesign agent .requiresRoutineHumanSupervisionOrIntervention))

/- § 81-102(6)
(6) “Contact information” means, for any person, a physical mailing address, email address, and
telephone number at which the person can be reached. -/
def contactInformation (p : Person) : Condition :=
  under "§ 81-102(6)" define "contact information" as
    fact (.contact p .reachablePhysicalMailingAddress) AND
    fact (.contact p .reachableEmailAddress) AND
    fact (.contact p .reachableTelephoneNumber)

end Delaware
