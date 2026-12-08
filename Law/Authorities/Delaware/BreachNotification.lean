import Law.Authorities.Delaware.DataBreach
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- 6 Del. C. § 12B-100
Any person who conducts business in this State and owns, licenses, or maintains personal
information shall implement and maintain reasonable procedures and practices to prevent the
unauthorized acquisition, use, modification, disclosure, or destruction of personal information
collected or maintained in the regular course of business. -/
def dataSecurity (c : Company) (i : Incident c) (h : Human) : Norm :=
  provision "6 Del. C. § 12B-100" when
    personalInformation c i h AND fact (.dataCustody c i h .conductsBusinessInDelaware) AND
      fact (.dataCustody c i h .processInRegularBusiness) AND (fact (.dataCustody c i h .owns) OR
      fact (.dataCustody c i h .licenses) OR
      fact (.dataCustody c i h .maintains))
  yields .must forAct ⟨c, .person i.controller, .person (.individual h), .maintainReasonableDataSecurity i⟩

/- 6 Del. C. § 12B-101(5)(d)
d. Substitute notice, if the person required to provide notice under this chapter demonstrates
that the cost of providing notice will exceed $75,000, or that the affected number of Delaware
residents to be notified exceeds 100,000 residents, or that the person does not have sufficient
contact information to provide notice. Substitute notice consists of all of the following:
1. Electronic notice if the person has email addresses for the members of the affected class of
Delaware residents.
2. Conspicuous posting of the notice on a website page of the person if the person maintains 1 or
more website pages.
3. Notice to major statewide media, including newspapers, radio, and television and publication
on the major social media platforms of the person providing notice.
4. Notice of the breach of security to the Attorney General. -/
def substituteNotice (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(5)(d)" define "qualifying substitute notice" as
    (.less (number 7500000) (fact (.noticeCost c i .directNoticeCost)) OR
     .less (number 100000) (fact (.affectedResidents c i .numberToNotify)) OR
       fact (.noticeMethod c i h .insufficientContactInformation)) AND
    (NOT (fact (.noticeMethod c i h .hasEmailAddresses) ) OR fact (.noticeMethod c i h .emailedAffectedClass)) AND
    (NOT (fact (.noticeMethod c i h .hasWebsite)) OR fact (.noticeMethod c i h .conspicuousWebsitePosting)) AND
    fact (.noticeMethod c i h .notifiedMajorStatewideMedia) AND
    fact (.noticeMethod c i h .publishedOnMajorSocialPlatforms) AND
    fact (.noticeMethod c i h .notifiedAG)

/- 6 Del. C. § 12B-101(5)
(5) “Notice” means any of the following:
a. Written notice.
b. Telephonic notice.
c. Electronic notice, if the notice provided is consistent with the provisions regarding
electronic records and signatures set forth in § 7001 of Title 15 of the United States Code or if
the person’s primary means of communication with the resident is by electronic means.
d. Substitute notice, if the person required to provide notice under this chapter demonstrates
that the cost of providing notice will exceed $75,000, or that the affected number of Delaware
residents to be notified exceeds 100,000 residents, or that the person does not have sufficient
contact information to provide notice. Substitute notice consists of all of the following:
1. Electronic notice if the person has email addresses for the members of the affected class of
Delaware residents.
2. Conspicuous posting of the notice on a website page of the person if the person maintains 1 or
more website pages.
3. Notice to major statewide media, including newspapers, radio, and television and publication
on the major social media platforms of the person providing notice.
4. Notice of the breach of security to the Attorney General. -/
def breachNoticeMethod (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(5)" define "permitted method of notice" as
    fact (.noticeMethod c i h .written) OR fact (.noticeMethod c i h .telephone) OR
    (fact (.noticeMethod c i h .electronic) AND (fact (.noticeMethod c i h .primaryCommunicationElectronic) OR
      fact (.noticeMethod c i h .consistentWithFederalESign))) OR substituteNotice c i h

/- 6 Del. C. § 12B-102(c)
(c) Notice required by subsection (a) of this section must be made without unreasonable delay but
not later than 60 days after determination of the breach of security, except in the following
situations:
(1) A shorter time is required under federal law.
(2) A law-enforcement agency determines that the notice will impede a criminal investigation and
such law-enforcement agency has made a request of the person that the notice be delayed. Any such
delayed notice must be made after such law-enforcement agency determines that notice will not
compromise the criminal investigation and so notifies the person of such determination.
(3) When a person otherwise required by subsection (a) of this section to provide notice, could
not, through reasonable diligence, identify within 60 days that the personal information of
certain residents of this State was included in a breach of security, such person must provide
the notice required by subsection (a) of this section to such residents as soon as practicable
after the determination that the breach of security included the personal information of such
residents, and must provide notice of the breach of security to the Attorney General within 60
days after the determination of the breach of security, unless such person provides or has
provided substitute notice in accordance with § 12B-101(5)d. of this title within 60 days after
the determination of the breach of security. -/
def ordinaryOuterNoticeDeadline (c : Company) (i : Incident c) (h : Human) : Amount .minutes :=
  under "6 Del. C. § 12B-102(c)" define "outer notice deadline before an authorized delay" as
    .ifElse (fact (.deadlineException c i h .shorterFederalDeadline)) (fact (.breachDates c i h .federalNoticeDueAt))
      (.plus (fact (.breachDates c i h .determinationAt)) (number (60*1440)))

/- 6 Del. C. § 12B-102(c)(2)
(c) Notice required by subsection (a) of this section must be made without unreasonable delay but
not later than 60 days after determination of the breach of security, except in the following
situations:
(1) A shorter time is required under federal law.
(2) A law-enforcement agency determines that the notice will impede a criminal investigation and
such law-enforcement agency has made a request of the person that the notice be delayed. Any such
delayed notice must be made after such law-enforcement agency determines that notice will not
compromise the criminal investigation and so notifies the person of such determination.
(3) When a person otherwise required by subsection (a) of this section to provide notice, could
not, through reasonable diligence, identify within 60 days that the personal information of
certain residents of this State was included in a breach of security, such person must provide
the notice required by subsection (a) of this section to such residents as soon as practicable
after the determination that the breach of security included the personal information of such
residents, and must provide notice of the breach of security to the Attorney General within 60
days after the determination of the breach of security, unless such person provides or has
provided substitute notice in accordance with § 12B-101(5)d. of this title within 60 days after
the determination of the breach of security. -/
def lawEnforcementDelay (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-102(c)(2)" define "delay requested by law enforcement" as
    fact (.deadlineException c i h .lawEnforcementFindsImpediment) AND
    fact (.deadlineException c i h .lawEnforcementRequestedDelay) AND NOT (fact (.deadlineException c i h .clearedAndNotified))

/- 6 Del. C. § 12B-102(b)
(b) A person that maintains computerized data that includes personal information that the person
does not own or license shall give notice to and cooperate with the owner or licensee of the
information of any breach of security immediately following determination of the breach of
security. For purposes of this subsection, “cooperation” includes sharing with the owner or
licensee information relevant to the breach. -/
def custodianNotice (c : Company) (i : Incident c) (h : Human) (owner : Person) : Norm :=
  provision "6 Del. C. § 12B-102(b)" when
    breachOfSecurity c i h AND fact (.breachResponse c i h .sufficientEvidenceOfAcquisition) AND
      fact (.dataCustody c i h .maintains) AND NOT (fact (.dataCustody c i h .owns) OR
      fact (.dataCustody c i h .licenses)) AND fact (.dataOwner c i h owner .ownsOrLicensesTheseData)
  yields .must forAct ⟨c, .person i.controller, .person owner, .immediatelyNotifyOwnerAndCooperate i⟩

/- 6 Del. C. § 12B-103(a)
(a) Under this chapter, a person that maintains its own notice procedures as part of an
information security policy for the treatment of personal information, and whose procedures are
otherwise consistent with the timing requirements of this chapter is deemed to be in compliance
with the notice requirements of this chapter if the person notifies affected Delaware residents
in accordance with its policies in the event of a breach of security. -/
def ownNoticeProcedures (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-103(a)" define "notice requirements deemed satisfied" as
    fact (.otherProcedures c i h .hasOwnNotificationProcedures) AND
    fact (.otherProcedures c i h .partOfSecurityPolicy) AND
    fact (.otherProcedures c i h .appropriatelyTimed) AND
    fact (.otherProcedures c i h .notifiesAffectedResidentsPerPolicy)

/- 6 Del. C. § 12B-103(b)
(b) Under this chapter, a person that is regulated by state or federal law, including the Health
Insurance Portability and Accountability Act of 1996 (P.L. 104-191, as amended) and the Gramm
Leach Bliley Act (15 U.S.C. § 6801 et seq., as amended) and that maintains procedures for a
breach of security pursuant to the laws, rules, regulations, guidance, or guidelines established
by its primary or functional state or federal regulator is deemed to be in compliance with §
12B-102(c) of this title if the person notifies affected Delaware residents in accordance with
the maintained procedures when a breach of security occurs. -/
def regulatedTimingCompliance (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-103(b)" define "deemed compliance with subsection 102(c)" as
    fact (.otherProcedures c i h .subjectToRegulator) AND
    fact (.otherProcedures c i h .maintainsRegulatorRequiredProcedures) AND
    fact (.otherProcedures c i h .notifiesResidentsUnderThoseProcedures)

/- 6 Del. C. § 12B-102(f)
(f) In the case of a breach of security involving personal information defined in §
12B-101(7)a.5. of this title for login credentials of an email account furnished by the person,
the person cannot comply with this section by providing the security breach notification to such
email address, but may instead comply with this section by providing notice by another method
described in § 12B-101(5) of this title or by clear and conspicuous notice delivered to the
resident online when the resident is connected to the online account from an Internet Protocol
address or online location from which the person knows the resident customarily accesses the
account. -/
def properNotice (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-102(f)" define "notice to a resident whose provider-issued email credentials were breached" as
    .ifElse (fact (.personalData c i h .loginWithCredential) AND fact (.loginNotices c i h .providerIssuedCompromisedEmail))
     ((breachNoticeMethod c i h AND NOT (fact (.loginNotices c i h .sentOnlyToAffectedEmail))) OR
       fact (.loginNotices c i h .conspicuousOnlineNoticeAtCustomaryLocation))
     (breachNoticeMethod c i h)

/- 6 Del. C. § 12B-102(a),(c)
(a) Any person who conducts business in this State and who owns or licenses computerized data
that includes personal information shall provide notice of any breach of security following
determination of the breach of security to any resident of this State whose personal information
was breached or is reasonably believed to have been breached, unless, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
def notifyResident (c : Company) (i : Incident c) (affected h : Human) : Norm :=
  provision "6 Del. C. § 12B-102(a),(c)" when
    residentNotice c i affected h AND NOT (lawEnforcementDelay c i h)
  yields .must forAct ⟨c, .person i.controller, .person (.individual h), .notifyAffectedResidentWithoutUnreasonableDelay i⟩

end Delaware
