import Law.Authorities.Delaware.EntityFormation

namespace Delaware
open Legislation

/- 6 Del. C. § 18-301(a),(b)(1)
(a) In connection with the formation of a limited liability company, a person is admitted as a
member of the limited liability company upon the later to occur of:
(1) The formation of the limited liability company; or
(2) The time provided in and upon compliance with the limited liability company agreement or, if
the limited liability company agreement does not so provide, when the person’s admission is
reflected in the records of the limited liability company or as otherwise provided in the limited
liability company agreement.
(b) After the formation of a limited liability company, a person is admitted as a member of the
limited liability company:
(1) In the case of a person who is not an assignee of a limited liability company interest,
including a person acquiring a limited liability company interest directly from the limited
liability company and a person to be admitted as a member of the limited liability company
without acquiring a limited liability company interest in the limited liability company at the
time provided in and upon compliance with the limited liability company agreement or, if the
limited liability company agreement does not so provide, upon the consent of all members or as
otherwise provided in the limited liability company agreement; -/
def directLLCAdmission (o : Org) (p : Person) : Condition :=
  under "6 Del. C. § 18-301(a),(b)(1)" define "admission to an LLC on formation or by direct admission" as
    delawareLLC o AND .ifElse (fact (.llcAdmission o p .agreementProvidesAdmissionTime))
     (fact (.llcAdmission o p .agreementTimeReached) AND fact (.llcAdmission o p .agreementAdmissionConditionsMet))
     (.ifElse (fact (.llcAdmission o p .afterFormation))
       (fact (.llcAdmission o p .notAssignee) AND fact (.llcAdmission o p .allMembersConsented))
       (fact (.llcAdmission o p .admissionReflectedInRecords)))

end Delaware
