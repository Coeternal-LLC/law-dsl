import Law.Delaware.Chapter81.General.RegisteredAgents

namespace Delaware
open Legislation

/- § 81-701
§ 81-701. Service of process. (a) A litigant may serve legal process on an AIC by delivering a
copy to the registered agent. A litigant may serve the registered agent by serving any director,
officer, or similar representative of the registered agent. (b) If a litigant cannot serve the
registered agent, or if the AIC does not have a registered agent, the litigant may serve the AIC
by serving process on the Secretary of State in accordance with guidelines, rules, or regulations
established by the Secretary of State. After being served, the Secretary of State must promptly
notify the member representative using the member representative’s last known contact
information. The method of notice must establish a record showing that process was sent and
delivered. The notice must include a copy of the process and any other papers served on the
Secretary of State. -/
def served (c : Company) (s : Suit c) (agent : Org) : Condition :=
  under "§ 81-701" define "service of process on AIC" as
    (servingAgent c agent AND (fact (.service c s agent .copyDeliveredToRegisteredAgent) OR
      fact (.service c s agent .servedOfficerDirectorOrRepresentative))) OR
    ((fact (.service c s agent .registeredAgentCannotBeServed) OR fact (.service c s agent .companyHasNoRegisteredAgent)) AND
      fact (.service c s agent .servedSecretaryUnderGuidelines))

/- § 81-110(b)
(b) The Secretary of State must maintain for at least 5 years a record reflecting each service of
process on the Secretary of State under this chapter, which must include the names of the
plaintiff and defendant, caption, case number, and nature of the proceeding and the day and time
when the service was made and the return date. -/
def retainProcessLog (c : Company) (s : Suit c) : Norm :=
  provision "§ 81-110(b)" when
    actInForce AND (atLeast .clock (fact (.returnDate c s .serviceOnSecretaryAt)) AND
      .less .clock (.shiftMonths (fact (.returnDate c s .serviceOnSecretaryAt)) 60))
  yields .must forAct ⟨c, .secretary, .public, .maintainProcessRecordWithPartiesCaptionNumberNatureAndDates s⟩

end Delaware
