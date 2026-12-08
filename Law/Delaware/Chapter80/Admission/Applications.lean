import Law.Delaware.Chapter81.Formation.Certificate
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 8005(c),(e),(f)
(c)(2) of this section. (4) A description of the innovation desired to be tested, including
statements regarding all of the following: a. How the innovation would benefit the public. b. How
the innovation is or would be subject to regulation in the absence of the regulatory sandbox. c.
What risks the innovation will present to the public or to a person that is not a counterparty.
d. What risks will confront a counterparty while the counterparty uses the innovation or
interacts with the sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation
in the regulatory sandbox would enable a successful test of the innovation. f. How the eligible
sandbox applicant will ensure the data security of a counterparty’s or third party’s data that
may come into the control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A
description of the proposed testing plan, including estimated time periods for market entry,
market exit, and the pursuit of necessary licensure or authorization. (6) A plan for how the
eligible sandbox applicant will wind down the test under all of the following circumstances: a.
Following the eligible sandbox applicant’s ending of participation in the regulatory sandbox at
the conclusion of the regulatory sandbox period, including continuation or transition of the
eligible sandbox applicant’s ongoing obligation to a counterparty. b. Following the eligible
sandbox applicant’s voluntary ending participation in the regulatory sandbox before the
conclusion of the regulatory sandbox period, including how commercial relationships will be wound
down or terminated. c. Following the Sandbox Administrator’s or Sandbox Committee’s suspension or
revocation of the eligible sandbox applicant’s participation in the regulatory sandbox before the
conclusion of the eligible sandbox applicant’s regulatory sandbox period, including all of the
following: 1. A description of the emergency measures available to the eligible sandbox applicant
to promptly cease any unauthorized activity by the AI agent. 2. How the eligible sandbox
applicant will fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty.
(7) A description of any commercial obligations the eligible sandbox applicant anticipates would
exist beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for
continuing to fulfill the commercial obligation in the absence of the eligible sandbox
applicant’s participation in the regulatory sandbox. (8) A list of each Code provision,
regulation, or licensing requirement the eligible sandbox applicant is seeking to be exempted
from while participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant
is adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox.
(e) An eligible sandbox applicant applying to participate in the regulatory sandbox shall submit
all of the following: (1) The application form adopted under subsection (c) of this section. (2)
The applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule.
(f) An eligible sandbox applicant must submit a separate application for each innovation the
eligible sandbox applicant seeks to test in the regulatory sandbox. -/
def completeApplication (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8005(c),(e),(f)" define "required application materials" as
    eligibleApplicant c o app AND applicantCapitalization o AND
    fact (.applicationMaterials c o app .separateApplicationForInnovation) AND
    fact (.applicationMaterials c o app .formSubmitted) AND
    fact (.applicationMaterials c o app .applicableFeePaid) AND
    fact (.applicationMaterials c o app .requestedInformationSubmitted) AND
    fact (.applicationMaterials c o app .personalAndContactDetails) AND
    fact (.applicationMaterials c o app .pointOfContact) AND
    fact (.applicationMaterials c o app .convictionsAndProceedingsDisclosed) AND
    fact (.applicationMaterials c o app .benefitAndRegulatoryStatus) AND
    fact (.applicationMaterials c o app .risksToPublicAndCounterparties) AND
    fact (.applicationMaterials c o app .howSandboxEnablesTest) AND
    fact (.applicationMaterials c o app .dataSecurityPlan) AND
    fact (.applicationMaterials c o app .testingSchedule) AND
    fact (.applicationMaterials c o app .windDownAtEnd) AND
    fact (.applicationMaterials c o app .voluntaryWindDown) AND
    fact (.applicationMaterials c o app .emergencyTerminationAndObligations) AND
    fact (.applicationMaterials c o app .ongoingCommercialObligationsPlan) AND
    fact (.applicationMaterials c o app .listOfRequestedExemptions) AND
    fact (.applicationMaterials c o app .projectedCompanyCapitalization) AND
    fact (.applicationMaterials c o app .swornAcknowledgements)

/- § 8006(b)(2)–(4)
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
def decisionDeadline (c : Company) (o : Org) (app : Application c o) : Amount .minutes :=
  under "§ 8006(b)(2)–(4)" define "deadline for decision" as
    let base := Term.plus (fact (.applicationDate c o app .filedAt)) (number (30*1440))
    let committee := fact (.extensionDuration c o app .committeeMinutes)
    let agreed := fact (.extensionDuration c o app .agreedMinutes)
    .ifElse (fact (.extension c o app .mutualAgreement) AND atLeast (number (60*1440)) agreed)
      (.plus base agreed) (.ifElse (fact (.extension c o app .committeeGrantedOnce) AND
        atLeast (number (30*1440)) committee) (.plus base committee) base)

/- § 8006(a)(2)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
def reviewDeadline (c : Company) (o : Org) (app : Application c o) : Amount .minutes :=
  under "§ 8006(a)(2)" define "tenth business day following the filing" as
    .nthScheduledDay (fact (.applicationDate c o app .filedAt))
      (fact (.administratorCalendar .officeScheduledToOpenForOrdinaryBusiness)) 10 90

/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
def reviewCompleteness (c : Company) (o : Org) (app : Application c o) : Norm :=
  { (provision "§ 8006(a)" when
    actInForce AND (fact (.applicationFiled c o app .filed))
  yields .must forAct ⟨c, .administrator, .committee, .reviewCompletenessWithinTenBusinessDays o app⟩) with schedule := .byTime (reviewDeadline c o app) }

/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
def consultEachApplicableAgency (c : Company) (o : Org) (app : Application c o) : Norm :=
  { (provision "§ 8006(a)" when
    actInForce AND (fact (.applicationFiled c o app .filed))
  yields .must forAct ⟨c, .administrator, .committee, .consultEachApplicableAgencyWithinTenBusinessDays o app⟩) with schedule := .byTime (reviewDeadline c o app) }

/- § 8006(a)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox. -/
def makeRecommendation (c : Company) (o : Org) (app : Application c o) : Norm :=
  { (provision "§ 8006(a)" when
    actInForce AND (fact (.applicationFiled c o app .filed))
  yields .must forAct ⟨c, .administrator, .committee, .makeRecommendationWithinTenBusinessDays o app⟩) with schedule := .byTime (reviewDeadline c o app) }

/- § 8006(b)
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
def decideApplication (c : Company) (o : Org) (app : Application c o) : Norm :=
  { (provision "§ 8006(b)" when
    actInForce AND (fact (.applicationFiled c o app .filed))
  yields .must forAct ⟨c, .committee, .person (.organization o), .approveOrDenyByDecisionDeadline o app⟩) with schedule := .byTime (decisionDeadline c o app) }

/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
def dutyToAuthorize (c : Company) (o : Org) (app : Application c o) : Norm :=
  provision "§ 8006(f)" when
    actInForce AND (approval c o app)
  yields .must forAct ⟨c, .administrator, .person (.organization o), .authorizeFormation o app⟩

/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
def dutyToRegister (c : Company) (f : Formation c) : Norm :=
  provision "§ 8006(f)" when
    actInForce AND (formed c f)
  yields .must forAct ⟨c, .administrator, .person (.organization f.founder), .issueRegistrationNumber f.founder f.application⟩

/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
def establishApplicationFee (c : Company) : Norm :=
  provision "§ 8005" when
    actInForce
  yields .must forAct ⟨c, .committee, .public, .establishApplicationFee⟩

/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
def depositFeesInSecretaryTransferAccount (c : Company) : Norm :=
  provision "§ 8005" when
    actInForce
  yields .must forAct ⟨c, .administrator, .secretary, .depositFeesInSecretaryTransferAccount⟩

/- § 8005
§ 8005. Regulatory sandbox application requirements; application fee. (a) Beginning on [the date
of implementation of Section 2 of this Act under Section 4 of this Act] and until the date
established by the Sandbox Committee by rule, an eligible sandbox applicant may apply to the
Sandbox Committee to participate in the regulatory sandbox to test an innovation. (b) An eligible
sandbox applicant is eligible to apply to participate in the regulatory sandbox if the eligible
sandbox applicant meets all of the following: (1) Is an entity organized under the laws of this
State. (2) Is otherwise qualified to be a member of an artificially intelligent company under
Chapter 81 of this title. (3) Any other requirement established by the Sandbox Administrator or
Sandbox Committee. (c) The Sandbox Committee shall adopt and make publicly available a form for
an eligible sandbox applicant to use to apply to participate in the regulatory sandbox. The form
must, at a minimum, include a request for all of the following information: (1) Relevant personal
and contact information for the eligible sandbox applicant, including the point of contact
required under paragraph (c)(2) of this section. The personal and contact information must
include full legal names, business addresses, telephone numbers, email addresses, website
addresses, and any other information the Sandbox Committee deems necessary. (2) The individual
who is to serve as the point of contact between the eligible sandbox applicant and the Sandbox
Committee or Sandbox Administrator. (3) Disclosure of all criminal convictions, civil judgments,
administrative investigations, sanctions, enforcement actions, or regulatory proceedings in this
State or another jurisdiction concerning the eligible sandbox applicant and the eligible sandbox
applicant’s key personnel, including the point of contact required under paragraph (c)(2) of this
section. (4) A description of the innovation desired to be tested, including statements regarding
all of the following: a. How the innovation would benefit the public. b. How the innovation is or
would be subject to regulation in the absence of the regulatory sandbox. c. What risks the
innovation will present to the public or to a person that is not a counterparty. d. What risks
will confront a counterparty while the counterparty uses the innovation or interacts with the
sandbox-authorized AIC. e. How the eligible sandbox applicant’s participation in the regulatory
sandbox would enable a successful test of the innovation. f. How the eligible sandbox applicant
will ensure the data security of a counterparty’s or third party’s data that may come into the
control of the eligible sandbox applicant or the sandbox-authorized AIC. (5) A description of the
proposed testing plan, including estimated time periods for market entry, market exit, and the
pursuit of necessary licensure or authorization. (6) A plan for how the eligible sandbox
applicant will wind down the test under all of the following circumstances: a. Following the
eligible sandbox applicant’s ending of participation in the regulatory sandbox at the conclusion
of the regulatory sandbox period, including continuation or transition of the eligible sandbox
applicant’s ongoing obligation to a counterparty. b. Following the eligible sandbox applicant’s
voluntary ending participation in the regulatory sandbox before the conclusion of the regulatory
sandbox period, including how commercial relationships will be wound down or terminated. c.
Following the Sandbox Administrator’s or Sandbox Committee’s suspension or revocation of the
eligible sandbox applicant’s participation in the regulatory sandbox before the conclusion of the
eligible sandbox applicant’s regulatory sandbox period, including all of the following: 1. A
description of the emergency measures available to the eligible sandbox applicant to promptly
cease any unauthorized activity by the AI agent. 2. How the eligible sandbox applicant will
fulfill or transfer the eligible sandbox applicant’s obligation to a counterparty. (7) A
description of any commercial obligations the eligible sandbox applicant anticipates would exist
beyond the regulatory sandbox period and the eligible sandbox applicant’s plan for continuing to
fulfill the commercial obligation in the absence of the eligible sandbox applicant’s
participation in the regulatory sandbox. (8) A list of each Code provision, regulation, or
licensing requirement the eligible sandbox applicant is seeking to be exempted from while
participating in the regulatory sandbox. (9) Proof that the eligible sandbox applicant is
adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be
adequately capitalized. (10) A sworn acknowledgement from the eligible sandbox applicant as to
all of the following: a. That, if approved for participation in the regulatory sandbox, all of
the following apply: 1. The eligible sandbox applicant is deemed to have consented, and does
consent, to personal jurisdiction in this State for all purposes related to the regulatory
sandbox, including for the purpose of a dispute arising out of or in connection with a
transaction of the sandbox-authorized AIC involving an innovation that is authorized under this
chapter, and is deemed to have agreed, and does agree, that the Court of Chancery is the
exclusive forum for the resolution of the dispute. 2. The eligible sandbox applicant is required
to form an AIC under Chapter 81 of this title and that the eligible sandbox applicant will serve
as the member of the AIC. b. That the eligible sandbox applicant must make all records relevant
to the eligible sandbox applicant’s participation in the regulatory sandbox available for audit
by the Sandbox Administrator on request. c. That the eligible sandbox applicant must promptly
notify the Sandbox Administrator of an adverse event, as provided by rules adopted by the Sandbox
Committee. d. That the eligible sandbox applicant must provide periodic reports to the Sandbox
Administrator regarding the eligible sandbox applicant’s participation in the regulatory sandbox.
e. That the eligible sandbox applicant must comply with all laws not specifically exempted by the
Sandbox Committee under § 8006(g) of this title. f. That the eligible sandbox applicant has the
technical and operational ability to terminate the eligible sandbox applicant’s AI agent at the
end of the eligible sandbox applicant’s regulatory sandbox period or sooner if the Sandbox
Administrator or Sandbox Committee suspends or revokes the eligible sandbox applicant’s
participation in the regulatory sandbox. (d)(1) The Sandbox Committee shall establish a fee for
an application to participate in the regulatory sandbox. (2) A fee established under this
subsection must approximate and reasonably reflect the costs necessary to defray the Sandbox
Committee’s and Sandbox Administrator’s expenses in implementing, administering, and enforcing
the regulatory sandbox. (3) The Sandbox Administrator shall deposit all moneys collected from
fees established under this subsection into the Secretary of State’s Transfer Account. (e) An
eligible sandbox applicant applying to participate in the regulatory sandbox shall submit all of
the following: (1) The application form adopted under subsection (c) of this section. (2) The
applicable fee established under subsection (d) of this section. (3) Any other information
requested by the Sandbox Administrator or the Sandbox Committee or required by rule. (f) An
eligible sandbox applicant must submit a separate application for each innovation the eligible
sandbox applicant seeks to test in the regulatory sandbox. -/
def publishApplicationForm (c : Company) : Norm :=
  provision "§ 8005" when
    actInForce
  yields .must forAct ⟨c, .committee, .public, .publishApplicationForm⟩

end Delaware
