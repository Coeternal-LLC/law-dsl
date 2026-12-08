import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- § 81-109(b)
(b) Qualifications of registered agent. (1) A registered agent must serve as registered agent for
more than 50 entities that are not AICs. (2) A registered agent must: a. Maintain a Delaware
business license; b. Have a business office in this State that is generally open during normal
business hours to accept service of process and perform the functions of a registered agent
required by this chapter; and c. Have an officer, director, or managing agent who is an
individual generally present at the office during normal business hours. (3) A registered agent
must not operate solely through a virtual office, mail forwarding service, or similar mechanism
that would enable the registered agent to operate solely by means of remote communication. -/
def qualifiedRegisteredAgent (agent : Org) : Condition :=
  under "§ 81-109(b)" define "qualified registered agent" as
    .less (number 50) (fact (.clientCount agent .nonAICEntitiesServed)) AND
    fact (.officeQualification agent .delawareBusinessLicense) AND
    fact (.officeQualification agent .inStateOffice) AND
    fact (.officeQualification agent .normallyOpenForService) AND
    fact (.officeQualification agent .officerDirectorOrManagingIndividualGenerallyPresent) AND
      NOT (fact (.officeQualification agent .solelyVirtualOrForwarding))

end Delaware
