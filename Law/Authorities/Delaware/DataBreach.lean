import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 6 Del. C. § 12B-101(7)
(7) a. “Personal information” means a Delaware resident’s first name or first initial and last
name in combination with any 1 or more of the following data elements that relate to that
individual:
1. Social Security number.
2. Driver’s license number or state or federal identification card number.
3. Account number, credit card number, or debit card number, in combination with any required
security code, access code, or password that would permit access to a resident’s financial
account.
4. Passport number.
5. A username or email address, in combination with a password or security question and answer
that would permit access to an online account.
6. Medical history, medical treatment by a health-care professional, diagnosis of mental or
physical condition by a health care professional, or deoxyribonucleic acid profile.
7. Health insurance policy number, subscriber identification number, or any other unique
identifier used by a health insurer to identify the person.
8. Unique biometric data generated from measurements or analysis of human body characteristics
for authentication purposes.
9. An individual taxpayer identification number.
b. “Personal information” does not include publicly available information that is lawfully made
available to the general public from federal, state, or local government records or widely-
distributed media. -/
def personalInformation (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(7)" define "personal information of this resident in this incident" as
    fact (.personalData c i h .delawareResident) AND
    fact (.personalData c i h .firstNameOrInitial) AND
    fact (.personalData c i h .lastName) AND
    (fact (.personalData c i h .socialSecurity) OR
    fact (.personalData c i h .driversLicenseOrID) OR
    fact (.personalData c i h .financialAccountWithAccess) OR
    fact (.personalData c i h .passport) OR
    fact (.personalData c i h .loginWithCredential) OR
    fact (.personalData c i h .medicalOrDNA) OR
    fact (.personalData c i h .healthInsurance) OR
    fact (.personalData c i h .biometricForAuthentication) OR
    fact (.personalData c i h .taxpayerID)) AND
    NOT (fact (.personalData c i h .publicFromGovernmentOrWidelyDistributedMedia))

/- 6 Del. C. § 12B-101(3)
(1) “Breach of security” means as follows:
a. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information. Good faith acquisition of personal
information by an employee or agent of any person for the purposes of such person is not a breach
of security, provided that the personal information is not used for an unauthorized purpose or
subject to further unauthorized disclosure.
b. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information is not a breach of security to the extent
that personal information contained therein is encrypted, unless such unauthorized acquisition
includes, or is reasonably believed to include, the encryption key and the person that owns or
licenses the encrypted information has a reasonable belief that the encryption key could render
that personal information readable or useable.
(2) “Determination of the breach of security” means the point in time at which a person who owns,
licenses, or maintains computerized data has sufficient evidence to conclude that a breach of
security of such computerized data has taken place.
(3) “Encrypted” means personal information that is rendered unusable, unreadable, or
indecipherable through a security technology or methodology generally accepted in the field of
information security.
(4) “Encryption key” means the confidential key or process designed to render the encrypted
personal information useable, readable, and decipherable.
(5) “Notice” means any of the following: -/
def encrypted (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(3)" define "encrypted" as
    fact (.acquisition c i h .renderedUnusableUnreadableOrIndecipherable) AND
    fact (.acquisition c i h .generallyAcceptedSecurityMethod)

/- 6 Del. C. § 12B-101(1)(a)
(1) “Breach of security” means as follows:
a. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information. Good faith acquisition of personal
information by an employee or agent of any person for the purposes of such person is not a breach
of security, provided that the personal information is not used for an unauthorized purpose or
subject to further unauthorized disclosure.
b. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information is not a breach of security to the extent
that personal information contained therein is encrypted, unless such unauthorized acquisition
includes, or is reasonably believed to include, the encryption key and the person that owns or
licenses the encrypted information has a reasonable belief that the encryption key could render
that personal information readable or useable.
(2) “Determination of the breach of security” means the point in time at which a person who owns,
licenses, or maintains computerized data has sufficient evidence to conclude that a breach of
security of such computerized data has taken place.
(3) “Encrypted” means personal information that is rendered unusable, unreadable, or
indecipherable through a security technology or methodology generally accepted in the field of
information security.
(4) “Encryption key” means the confidential key or process designed to render the encrypted
personal information useable, readable, and decipherable.
(5) “Notice” means any of the following: -/
def goodFaithAcquisition (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(1)(a)" define "employee or agent exception" as
    fact (.acquisition c i h .employeeOrAgent) AND
    fact (.acquisition c i h .goodFaithAcquisition) AND
    fact (.acquisition c i h .forPrincipal) AND
    NOT (fact (.acquisition c i h .unauthorizedUse) OR
    fact (.acquisition c i h .furtherUnauthorizedDisclosure))

/- 6 Del. C. § 12B-101(1)(b)
(1) “Breach of security” means as follows:
a. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information. Good faith acquisition of personal
information by an employee or agent of any person for the purposes of such person is not a breach
of security, provided that the personal information is not used for an unauthorized purpose or
subject to further unauthorized disclosure.
b. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information is not a breach of security to the extent
that personal information contained therein is encrypted, unless such unauthorized acquisition
includes, or is reasonably believed to include, the encryption key and the person that owns or
licenses the encrypted information has a reasonable belief that the encryption key could render
that personal information readable or useable.
(2) “Determination of the breach of security” means the point in time at which a person who owns,
licenses, or maintains computerized data has sufficient evidence to conclude that a breach of
security of such computerized data has taken place.
(3) “Encrypted” means personal information that is rendered unusable, unreadable, or
indecipherable through a security technology or methodology generally accepted in the field of
information security.
(4) “Encryption key” means the confidential key or process designed to render the encrypted
personal information useable, readable, and decipherable.
(5) “Notice” means any of the following: -/
def keyException (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(1)(b)" define "key acquisition and reasonable belief of readability" as
    (fact (.acquisition c i h .keyAcquired) OR
    fact (.acquisition c i h .reasonablyBelievedKeyAcquired)) AND
     fact (.acquisition c i h .ownerReasonablyBelievesKeyCanDecode)

/- 6 Del. C. § 12B-101(1)
(1) “Breach of security” means as follows:
a. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information. Good faith acquisition of personal
information by an employee or agent of any person for the purposes of such person is not a breach
of security, provided that the personal information is not used for an unauthorized purpose or
subject to further unauthorized disclosure.
b. The unauthorized acquisition of computerized data that compromises the security,
confidentiality, or integrity of personal information is not a breach of security to the extent
that personal information contained therein is encrypted, unless such unauthorized acquisition
includes, or is reasonably believed to include, the encryption key and the person that owns or
licenses the encrypted information has a reasonable belief that the encryption key could render
that personal information readable or useable.
(2) “Determination of the breach of security” means the point in time at which a person who owns,
licenses, or maintains computerized data has sufficient evidence to conclude that a breach of
security of such computerized data has taken place.
(3) “Encrypted” means personal information that is rendered unusable, unreadable, or
indecipherable through a security technology or methodology generally accepted in the field of
information security.
(4) “Encryption key” means the confidential key or process designed to render the encrypted
personal information useable, readable, and decipherable.
(5) “Notice” means any of the following: -/
def breachOfSecurity (c : Company) (i : Incident c) (h : Human) : Condition :=
  under "6 Del. C. § 12B-101(1)" define "breach of security with respect to this resident’s data" as
    personalInformation c i h AND
    fact (.acquisition c i h .unauthorized) AND
    fact (.acquisition c i h .computerized) AND
    (fact (.acquisition c i h .compromisedSecurity) OR
    fact (.acquisition c i h .compromisedConfidentiality) OR
    fact (.acquisition c i h .compromisedIntegrity)) AND
    NOT (goodFaithAcquisition c i h) AND (NOT (encrypted c i h) OR keyException c i h)

/- 6 Del. C. § 12B-102(a)
(a) Any person who conducts business in this State and who owns or licenses computerized data
that includes personal information shall provide notice of any breach of security following
determination of the breach of security to any resident of this State whose personal information
was breached or is reasonably believed to have been breached, unless, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
def residentNotice (c : Company) (i : Incident c) (affected h : Human) : Condition :=
  under "6 Del. C. § 12B-102(a)" define "resident must receive notice" as
    fact (.breachResponse c i h .conductsBusinessInDelaware) AND
    fact (.breachResponse c i h .ownsOrLicensesData) AND
    fact (.breachResponse c i h .sufficientEvidenceOfAcquisition) AND
    breachOfSecurity c i affected AND (breachOfSecurity c i h OR fact (.breachResponse c i h .reasonablyBelievedResidentAffected)) AND
    NOT (fact (.breachResponse c i h .appropriateInvestigation) AND
         fact (.breachResponse c i h .reasonablyDeterminesHarmUnlikely))

/- 6 Del. C. § 12B-102(d)
(d) If the affected number of Delaware residents to be notified exceeds 500 residents, the person
required to provide notice shall, not later than the time when notice is provided to the
resident, also provide notice of the breach of security to the Attorney General. -/
def alsoNotifyAG (c : Company) (i : Incident c) (affected h : Human) : Condition :=
  under "6 Del. C. § 12B-102(d)" define "Attorney General notice no later than resident notice" as
    residentNotice c i affected h AND .less (number 500) (fact (.affectedResidents c i .numberToNotify))

/- 6 Del. C. § 12B-102(e)
(e) If the breach of security includes a Social Security number, the person shall offer to each
resident, whose personal information, including Social Security number, was breached or is
reasonably believed to have been breached, credit monitoring services at no cost to such resident
for a period of 1 year. Such person shall provide all information necessary for such resident to
enroll in such services and shall include information on how such resident can place a credit
freeze on such resident’s credit file. Such services are not required if, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
def creditMonitoring (c : Company) (i : Incident c) (affected h : Human) : Condition :=
  under "6 Del. C. § 12B-102(e)" define "one year of credit monitoring at no cost" as
    residentNotice c i affected h AND fact (.personalData c i h .socialSecurity)

end Delaware
