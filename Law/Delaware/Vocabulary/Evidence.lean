import Law.Delaware.Vocabulary.Types

namespace Delaware
open Legislation Legislation.Drafting

/- § 81-102(19)
(19) “Minimum capital amount” means an amount equal to the amount determined by the Secretary of
State. -/
set_option linter.unusedVariables false in
set_option maxHeartbeats 16000000 in
evidence_vocabulary Question withIssuer Issuer where
/- 6 Del. C. § 18-201(a),(b),(e)
(b) A limited liability company is formed at the time of the filing of the initial certificate of
formation in the office of the Secretary of State or at any later date or time specified in the
certificate of formation if, in either case, there has been substantial compliance with the
requirements of this section. A limited liability company formed under this chapter shall be a
separate legal entity, the existence of which as a separate legal entity shall continue until
cancellation of the limited liability company’s certificate of formation. -/
  | delawareLLCEntry (o : Org) fields [
      initialCertificateFiled, cancellationCertificateOnRegister]
    returns .truth issuedBy .witness citing "6 Del. C. § 18-201(a),(b),(e)"
/- 6 Del. C. § 17-201(a),(b),(e)
(b) A limited partnership is formed at the time of the filing of the initial certificate of
limited partnership in the Office of the Secretary of State or at any later date or time
specified in the certificate of limited partnership if, in either case, there has been
substantial compliance with the requirements of this section. A limited partnership formed under
this chapter shall be a separate legal entity, the existence of which as a separate legal entity
shall continue until cancellation of the limited partnership’s certificate of limited
partnership. -/
  | delawareLPEntry (o : Org) fields [
      initialCertificateFiled, cancellationCertificateOnRegister]
    returns .truth issuedBy .witness citing "6 Del. C. § 17-201(a),(b),(e)"
/- 12 Del. C. § 3810(a)
(2) A statutory trust is formed at the time of the filing of the initial certificate of trust in
the Office of the Secretary of State or at any later date or time specified in the certificate of
trust if, in either case, there has been substantial compliance with the requirements of this
section. A statutory trust formed under this chapter, unless otherwise provided in its
certificate of trust and in its governing instrument, shall be a separate legal entity. A
statutory trust as to which a certificate of trust has been filed and a governing instrument has
been adopted, regardless of the sequence of such acts, shall be duly formed, and the existence of
the statutory trust shall continue until cancellation of the statutory trust’s certificate of
trust. -/
  | delawareTrustEntry (o : Org) fields [
      initialCertificateFiled, cancellationCertificateOnRegister]
    returns .truth issuedBy .witness citing "12 Del. C. § 3810(a)"
/- 8 Del. C. § 106
Upon the filing with the Secretary of State of the certificate of incorporation, executed and
acknowledged in accordance with § 103 of this title, the incorporator or incorporators who signed
the certificate, and such incorporator's or incorporators' successors and assigns, shall, from
the date of such filing, be and constitute a body corporate, by the name set forth in the
certificate, subject to § 103(d) of this title and subject to dissolution or other termination of
its existence as provided in this chapter. -/
  | delawareCorporationEntry (o : Org) fields [
      initialCertificateFiled, dissolvedOrExistenceTerminated, incorporatingPersonsSignedInitialCertificate, terminationCertificateFiledBeforeDeferredEffect]
    returns .truth issuedBy .witness citing "8 Del. C. § 106"
/- 6 Del. C. §§ 17-201(b), 18-201(b); 12 Del. C. § 3810(a)(2); 8 Del. C. § 103(d)
“Any instrument filed in accordance with subsection (c) of this section shall be effective
upon its filing date.” Use the corresponding register and company, including a deferred
date as it appears in the filed instrument or a subsequent recorded amendment. -/
  | organicFilingClock (o : Org) (form : OrganicForm) fields [filedAt, specifiedEffectiveAt]
    returns .quantity .minutes issuedBy .witness citing "6 Del. C. §§ 17-201(b), 18-201(b); 12 Del. C. § 3810(a)(2); 8 Del. C. § 103(d)"
/- 6 Del. C. § 18-201(b) “or at any later date or time specified in the certificate of formation”. -/
  | organicFilingTiming (o : Org) (form : OrganicForm) fields [laterTimeSpecifiedInInstrument]
    returns .truth issuedBy .witness citing "Delaware organic certificate · deferred effect"
/- 1 Del. C. § 302(15)
(15) “Person” and “whoever” respectively include corporations, companies, associations, firms,
partnerships, societies and joint-stock companies, as well as individuals. -/
  | personForm (o : Org) fields [
      corporation, company, association, firm, partnership, society, jointStockCompany]
    returns .truth issuedBy .witness citing "1 Del. C. § 302(15)"
/- 8 Del. C. § 126
(a) No corporation organized under this chapter shall possess the power of issuing bills, notes,
or other evidences of debt for circulation as money, or the power of carrying on the business of
receiving deposits of money.
(b) Corporations organized under this chapter to buy, sell and otherwise deal in notes, open
accounts and other similar evidences of debt, or to loan money and to take notes, open accounts
and other similar evidences of debt as collateral security therefor, shall not be deemed to be
engaging in the business of banking. -/
  | bankActivity (c : Company) (a : Act c) fields [
      issuesDebtForCirculationAsMoney, receivesDepositsOfMoney, dealsInNotesOrAccounts, lendsAgainstNotesOrAccounts]
    returns .truth issuedBy .witness citing "8 Del. C. § 126"
/- § 81-203(a)
(a) An AIC may have any lawful purpose, regardless of whether for profit, except for the business
of banking as defined in § 126 of Title 8. -/
  | lawfulActivity (c : Company) (a : Act c) fields [
      permittedUnderGoverningLaw]
    returns .truth issuedBy .otherLaw "law applicable to the proposed activity" citing "§ 81-203(a)"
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
  | personalData (c : Company) (i : Incident c) (h : Human) fields [
      delawareResident, firstNameOrInitial, lastName, publicFromGovernmentOrWidelyDistributedMedia, socialSecurity, driversLicenseOrID, financialAccountWithAccess, passport, loginWithCredential, medicalOrDNA, healthInsurance, biometricForAuthentication, taxpayerID]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-101(7)"
/- 6 Del. C. § 12B-101(1)–(4)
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
  | acquisition (c : Company) (i : Incident c) (h : Human) fields [
      unauthorized, computerized, compromisedSecurity, compromisedConfidentiality, compromisedIntegrity, employeeOrAgent, goodFaithAcquisition, forPrincipal, unauthorizedUse, furtherUnauthorizedDisclosure, renderedUnusableUnreadableOrIndecipherable, generallyAcceptedSecurityMethod, keyAcquired, reasonablyBelievedKeyAcquired, ownerReasonablyBelievesKeyCanDecode]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-101(1)–(4)"
/- 6 Del. C. §§ 12B-101(2), 102(a),(b)
(a) Any person who conducts business in this State and who owns or licenses computerized data
that includes personal information shall provide notice of any breach of security following
determination of the breach of security to any resident of this State whose personal information
was breached or is reasonably believed to have been breached, unless, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
  | breachResponse (c : Company) (i : Incident c) (h : Human) fields [
      conductsBusinessInDelaware, ownsOrLicensesData, maintainsData, sufficientEvidenceOfAcquisition, appropriateInvestigation, reasonablyDeterminesHarmUnlikely, reasonablyBelievedResidentAffected]
    returns .truth issuedBy .witness citing "6 Del. C. §§ 12B-101(2), 102(a),(b)"
/- 6 Del. C. § 12B-102(d)
(e) If the breach of security includes a Social Security number, the person shall offer to each
resident, whose personal information, including Social Security number, was breached or is
reasonably believed to have been breached, credit monitoring services at no cost to such resident
for a period of 1 year. Such person shall provide all information necessary for such resident to
enroll in such services and shall include information on how such resident can place a credit
freeze on such resident’s credit file. Such services are not required if, after an appropriate
investigation, the person reasonably determines that the breach of security is unlikely to result
in harm to the individuals whose personal information has been breached. -/
  | affectedResidents (c : Company) (i : Incident c) fields [
      numberToNotify]
    returns .quantity .count issuedBy .witness citing "6 Del. C. § 12B-102(d)"
/- 6 Del. C. § 2532(a)
(a) A person engages in a deceptive trade practice when, in the course of a business, vocation,
or occupation, that person:
(1) Passes off goods or services as those of another;
(2) Causes likelihood of confusion or of misunderstanding as to the source, sponsorship,
approval, or certification of goods or services;
(3) Causes likelihood of confusion or of misunderstanding as to affiliation, connection, or
association with, or certification by, another;
(4) Uses deceptive representations or designations of geographic origin in connection with goods
or services;
(5) Represents that goods or services have sponsorship, approval, characteristics, ingredients,
uses, benefits, or quantities that they do not have, or that a person has a sponsorship,
approval, status, affiliation, or connection that the person does not have;
(6) Represents that goods are original or new if they are deteriorated, altered, reconditioned,
reclaimed, used, or secondhand;
(7) Represents that goods or services are of a particular standard, quality, or grade, or that
goods are of a particular style or model, if they are of another;
(8) Disparages the goods, services, or business of another by false or misleading representation
of fact;
(9) Advertises goods or services with intent not to sell them as advertised;
(10) Advertises goods or services with intent not to supply reasonably expectable public demand,
unless the advertisement discloses a limitation of quantity;
(11) Makes false or misleading statements of fact concerning the reasons for, existence of, or
amounts of, price reductions; or
(12) Engages in any other conduct which similarly creates a likelihood of confusion or of
misunderstanding. -/
  | tradePractice (c : Company) (a : Act c) fields [
      inCourseOfBusinessVocationOrOccupation, passesOff, likelySourceConfusion, likelyAffiliationConfusion, deceptiveOrigin, falseCharacteristics, usedGoodsAsNew, misstatesQuality, falseDisparagement, advertisesWithoutIntent, baitSupplyWithoutLimitation, falsePriceReduction, otherSimilarConfusion]
    returns .truth issuedBy .witness citing "6 Del. C. § 2532(a)"
/- 6 Del. C. § 2534
(a) This chapter does not apply to:
(1) Conduct in compliance with the orders or rules of, or a statute administered by, a federal,
state, or local governmental agency, or a board or commission organized under Professions and
Occupations in Title 24, and shall not be the subject of a private cause of action thereunder;
provided that said conduct has been addressed by the applicable statute, order, or rule of a
board or commission organized under Title 24 and said order or rule does not clearly conflict
with a specific provision of the consumer protection laws the Attorney General is charged to
enforce;
(2) Publishers, broadcasters, printers, or other persons engaged in the dissemination of
information or reproduction of printed or pictorial matter who publish, broadcast, or reproduce
material without knowledge of its deceptive character; or
(3) Actions or appeals pending on April 19, 1965.
(b) Section 2532(a)(2) and (3) of this title do not apply to the use of a service mark,
trademark, certification mark, collective mark, trade name, or other trade identification that
was used and not abandoned before April 19, 1965, if the use was in good faith and is otherwise
lawful except for this chapter. -/
  | tradeException (c : Company) (a : Act c) fields [
      compliesWithApplicableRegulatoryAuthority, satisfiesBoardAndConsumerLawProviso, disseminatesAsPublisherOrBroadcaster, lacksKnowledgeOfDeception, pendingApril191965, pre1965MarkUnabandonedGoodFaithOtherwiseLawful]
    returns .truth issuedBy .witness citing "6 Del. C. § 2534"
/- 6 Del. C. § 2513
(a) The act, use, or employment by any person of any deception, fraud, false pretense, false
promise, misrepresentation, unfair practice, or the concealment, suppression, or omission of any
material fact with intent that others rely upon such concealment, suppression, or omission, in
connection with the sale, lease, receipt, or advertisement of any merchandise, whether or not any
person has in fact been misled, deceived, or damaged thereby, is an unlawful practice. It shall
also be an unlawful practice to misrepresent the geographic location of a business or supplier
which raises or sells flowers and/or ornamental plants by any of the following:
(1) Listing a local telephone number in a local telephone directory if:
a. Calls to the telephone number are routinely forwarded or otherwise transferred to a business
location that is outside the calling area covered by the local telephone directory other than to
counties contiguous to this State; and
b. The listing fails to identify the locality and state of the supplier’s business; or
(2) Listing a fictitious business name or an assumed business name in a local telephone directory
if:
a. The name misrepresents the supplier’s geographic location; and
b. The listing fails to identify the locality and state of the supplier’s business.
(b) This section shall not apply:
(1) To the owner or publisher of newspapers, magazines, publications or printed matter wherein
such advertisement appears, or to the owner or operator of a radio or television station which
disseminates such advertisement when the owner, publisher or operator has no knowledge of the
intent, design or purpose of the advertiser; or
(2) To any advertisement or merchandising practice which is subject to and complies with the
rules and regulations, of and the statutes administered by, the Federal Trade Commission; or
(3) To matters subject to the jurisdiction of the Public Service Commission, or of the Insurance
Commissioner of this State, except for matters covered by § 1014 of Title 26, but only as they
relate to community-owned energy generating facilities.
(c) For purposes of this section, “in connection with” includes any unfair or deceptive conduct,
as enumerated in subsection (a) of this section, that occurs before, during, or after the sale,
lease, receipt, or advertisement of any merchandise. -/
  | consumerPractice (c : Company) (a : Act c) fields [
      connectedToSaleLeaseReceiptOrAdvertisement, deception, fraud, falsePretense, falsePromise, misrepresentation, unfairPractice, concealedSuppressedOrOmittedMaterialFact, intentOthersRely, floralLocalForwardOutsideAreaNotContiguous, floralFictitiousNameMisrepresentsPlace, supplierLocalityAndStateOmitted, innocentPublisher, ftcSubjectAndCompliant, utilityOrInsuranceJurisdiction, communityOwnedEnergyUnder1014]
    returns .truth issuedBy .witness citing "6 Del. C. § 2513"
/- Draft §§ 4–6
Section 4. Section 2 and Section 3 of this Act are effective immediately and is to be implemented
on the earlier of the following: (1) Six months from the date of this Act’s enactment. (2) The
date of publication in the Register of Regulations of a notice by the Sandbox Administrator that
Section 2 and Section 3 of this Act are to be implemented. Section 5. This Act expires 36 months
after this Act’s enactment into law, unless extended by subsequent action of the General
Assembly. Section 6. Section 1 and Sections 4 through 6 of this Act take effect on enactment of
this Act. -/
  | legislativeDates  fields [
      enactedAt, administratorPublicationAt, extendedExpiryAt]
    returns .quantity .minutes issuedBy .witness citing "Draft §§ 4–6"
/- Draft §§ 4–6
Section 4. Section 2 and Section 3 of this Act are effective immediately and is to be implemented
on the earlier of the following: (1) Six months from the date of this Act’s enactment. (2) The
date of publication in the Register of Regulations of a notice by the Sandbox Administrator that
Section 2 and Section 3 of this Act are to be implemented. Section 5. This Act expires 36 months
after this Act’s enactment into law, unless extended by subsequent action of the General
Assembly. Section 6. Section 1 and Sections 4 through 6 of this Act take effect on enactment of
this Act. -/
  | legislativeEvents  fields [
      implementationNoticePublished, subsequentAssemblyExtension]
    returns .truth issuedBy .witness citing "Draft §§ 4–6"
/- § 8007(a)(2)
(a) A sandbox participant must do all of the following: (1) Form an AIC under Chapter 81 of this
title. (2) Complete the test of the innovation within 24 months of the date the Sandbox
Administrator issues the sandbox participant a registration number. (3) Comply with all laws not
specifically exempted by the Sandbox Committee under § 8006(g) of this title. -/
  | registrationTime (c : Company) (o : Org) (app : Application c o) fields [
      issuedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 8007(a)(2)"
/- § 81-102(14)
(14) “Individual” means a living human being. -/
  | individualStatus (h : Human) fields [
      living]
    returns .truth issuedBy .witness citing "§ 81-102(14)"
/- § 81-102(2)
(2) “Artificial intelligence agent” or “AI agent” means a software system that perceives its
environment, makes autonomous decisions, and takes actions to implement specific, predetermined
goals without routine human supervision or intervention. -/
  | agentDesign (agent : Software) fields [
      perceivesEnvironment, decidesAutonomously, actsOnPredeterminedGoals, requiresRoutineHumanSupervisionOrIntervention]
    returns .truth issuedBy .witness citing "§ 81-102(2)"
/- § 81-102(4)–(5); 1 Del. C. § 302(12)
(4)a. “Cash” means: 1. Money; 2. Currency; or 3. A credit balance in any demand or deposit
account. b. “Cash” does not include a credit balance in a demand or deposit account that is
pledged as collateral or otherwise restricted. (5) “Cash equivalents” means highly liquid
marketable securities with original maturities of 3 months or less at the time of purchase that
are readily convertible to known amounts of cash and have an insignificant risk of changes in
value due to interest rate fluctuations. -/
  | assetFeatures (asset : Asset) fields [
      lawfulUSMoney, currency, demandOrDepositCredit, pledged, restricted, highlyLiquid, marketableSecurity, convertibleToKnownCash, insignificantInterestRateRisk]
    returns .truth issuedBy .witness citing "§ 81-102(4)–(5); 1 Del. C. § 302(12)"
/- § 81-102(5)
(5) “Cash equivalents” means highly liquid marketable securities with original maturities of 3
months or less at the time of purchase that are readily convertible to known amounts of cash and
have an insignificant risk of changes in value due to interest rate fluctuations. -/
  | maturity (asset : Asset) fields [
      originalAtPurchase]
    returns .quantity .months issuedBy .witness citing "§ 81-102(5)"
/- § 81-102(1)(d)–(e)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
  | assetValue (c : Company) (v : Valuation c) (asset : Asset) fields [
      cents]
    returns .quantity .cents issuedBy .witness citing "§ 81-102(1)(d)–(e)"
/- § 81-102(1)(d)–(e)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
  | inventoryEvidence (c : Company) (v : Valuation c) (assets : List Asset) fields [
      completeValuedInventory]
    returns .truth issuedBy .witness citing "§ 81-102(1)(d)–(e)"
/- § 81-102(1)(d)
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and (ii) the minimum capital amount; and e. Has
cash and cash equivalents at least equal to the minimum capital amount. -/
  | balance (c : Company) (v : Valuation c) fields [
      fixedLiabilities, contingentLiabilities]
    returns .quantity .cents issuedBy .witness citing "§ 81-102(1)(d)"
/- § 81-102(1)(a)–(c) · stipulated financial evidence; no decider named
(1) “Adequately capitalized” means, as of any date of determination, that the AIC: a. Has the
ability to continue as a going concern; b. Possesses sufficient capital for the businesses in
which it is engaged; c. Can pay the AIC’s debts as the debts become due in the ordinary course of
the AIC’s activities and affairs; d. Has total assets exceeding the sum of (i) the AIC’s total
liabilities, including contingent liabilities, and -/
  | capitalFindings (c : Company) (v : Valuation c) fields [
      ableToContinueAsGoingConcern, sufficientCapitalForActualBusinesses, canPayDebtsAsTheyFallDue]
    returns .truth issuedBy .witness citing "§ 81-102(1)(a)–(c) · stipulated financial evidence; no decider named"
/- § 81-102(19)
(19) “Minimum capital amount” means an amount equal to the amount determined by the Secretary of
State. -/
  | capitalParameter (c : Company) fields [
      minimumAmount]
    returns .quantity .cents issuedBy .secretary citing "§ 81-102(19)"
/- § 81-102(24); § 8001(10)
(24) “Record,” used as a noun, means information: a. Inscribed on a tangible medium; or b. Stored
in an electronic or other medium and retrievable in perceivable form.
(10)a. “Record” means information that meets any of the following: 1. Is inscribed on a tangible
medium. 2. Is stored in an electronic or other medium and retrievable in perceivable form. b.
“Record” includes all information and data that an AI agent receives as input or creates as
output. -/
  | recordMedium (c : Company) (r : FileRecord c) fields [
      inscribedOnTangibleMedium, storedInMedium, perceivablyRetrievable, aiInput, aiOutput]
    returns .truth issuedBy .witness citing "§ 81-102(24); § 8001(10)"
/- § 81-102(26)
(26) “Sign” means, with present intent to authenticate or adopt a record: a. Execute or adopt a
tangible symbol; or b. Attach to or logically associate with the record an electronic symbol,
sound, or process. -/
  | signature (c : Company) (p : Person) (r : FileRecord c) fields [
      presentIntentToAuthenticateOrAdopt, tangibleSymbolExecutedOrAdopted, electronicSymbolSoundOrProcessAttachedOrAssociated]
    returns .truth issuedBy .witness citing "§ 81-102(26)"
/- §§ 81-114, 81-115
§ 81-114. Effective date and time for filing. (a) A filing is effective on the date and at the
time the Secretary of State files the filing or at a future effective date and time specified in
the filing. (b) A future effective date and time cannot be more than 90 days after the date of
filing. If the filing specifies a future effective date but not a future effective time, then the
effective time is 12:01 a.m. on the effective date.
§ 81-115. Termination of filings before effectiveness. (a) A person may withdraw a filing before
the filing takes effect by delivering to the Secretary of State a certificate of termination. (b)
A certificate of termination must: (1) Be signed by the person permitted or required to sign the
filing being terminated; and (2) Identify the filing to be terminated. (c) On filing by the
Secretary of State of a certificate of termination, the action or transaction evidenced by the
terminated filing does not take effect. -/
  | filingTime (c : Company) (f : Filing c) fields [
      filedAt, futureEffectiveAt, terminationFiledAt]
    returns .quantity .minutes issuedBy .witness citing "§§ 81-114, 81-115"
/- §§ 81-114, 81-115
§ 81-114. Effective date and time for filing. (a) A filing is effective on the date and at the
time the Secretary of State files the filing or at a future effective date and time specified in
the filing. (b) A future effective date and time cannot be more than 90 days after the date of
filing. If the filing specifies a future effective date but not a future effective time, then the
effective time is 12:01 a.m. on the effective date.
§ 81-115. Termination of filings before effectiveness. (a) A person may withdraw a filing before
the filing takes effect by delivering to the Secretary of State a certificate of termination. (b)
A certificate of termination must: (1) Be signed by the person permitted or required to sign the
filing being terminated; and (2) Identify the filing to be terminated. (c) On filing by the
Secretary of State of a certificate of termination, the action or transaction evidenced by the
terminated filing does not take effect. -/
  | filingFeatures (c : Company) (f : Filing c) fields [
      futureDateSpecified, futureTimeSpecified, physicallyFiled, terminationCertificatePhysicallyFiled, identifiedAsInitialCertificate, namedInitialMemberPersonallySignedTermination, identifiesFiling]
    returns .truth issuedBy .witness citing "§§ 81-114, 81-115"
/- § 8005(b)(3)
(b) An eligible sandbox applicant is eligible to apply to participate in the regulatory sandbox
if the eligible sandbox applicant meets all of the following: (1) Is an entity organized under
the laws of this State. (2) Is otherwise qualified to be a member of an artificially intelligent
company under Chapter 81 of this title. (3) Any other requirement established by the Sandbox
Administrator or Sandbox Committee. -/
  | eligibleExtras (c : Company) (o : Org) (app : Application c o) fields [
      requirementsOfAdministratorAndCommitteeMet]
    returns .truth issuedBy .witness citing "§ 8005(b)(3)"
/- § 8002(a),(e),(f)
(a) The Sandbox Committee is established, which consists of all of the following: (1) The
following members, or a designee appointed by a member serving by virtue of position, who are
voting members of the Sandbox Committee: a. The Secretary of State. b. The Attorney General. c.
The Chief Justice of the Supreme Court. d. The Chair of the AI Commission. e. Two individuals who
are licensed to practice law in this State, appointed by the Governor. f. Two individuals with
experience in developing or implementing AI, appointed by the Governor. g. Two individuals,
appointed by the Secretary of State. (2) The following members, who are non-voting members of the
Sandbox Committee: a. A member of the House of Representatives from the majority caucus,
appointed by the Speaker of the House of Representatives. b. A member of the House of
Representatives from the minority caucus, appointed by the Speaker of the House of
Representatives. c. A member of the Senate from the majority caucus, appointed by the President
Pro Tempore of the Senate. d. A member of the Senate from the minority caucus, appointed by the
President Pro Tempore of the Senate.
(e) A quorum of the Sandbox Committee is a majority of the voting members of the Sandbox
Committee under paragraph (a)(1) of this section.
(f) Official action by the Sandbox Committee requires the approval of a majority of the voting
members of the Sandbox Committee under paragraph (a)(1) of this section. -/
  | seatVote (c : Company) (o : Org) (app : Application c o) (seat : Fin 10) fields [
      approved, present]
    returns .truth issuedBy .witness citing "§ 8002(a),(e),(f)"
/- § 8006(d)–(g)
(d)(1) The Sandbox Administrator shall consult with each applicable agency before making a
recommendation to the Sandbox Committee regarding an application. (2) The Sandbox Administrator’s
consultation with an applicable agency may include requesting any of the following information
regarding an eligible sandbox applicant applying to participate in the regulatory sandbox: a.
Whether the applicable agency has previously done any of the following: 1. Issued a license or
other authorization to the eligible sandbox applicant. 2. Investigated, sanctioned, or pursued
legal action against the eligible sandbox applicant. b. Whether the eligible sandbox applicant
could obtain a license or other authorization from the applicable agency after the eligible
sandbox applicant ends participation in the regulatory sandbox. (3) The Sandbox Administrator’s
consultation with an applicable agency must include requesting whether the applicable agency will
approve that the Sandbox Committee grant an exemption to a Code provision, regulation, or
licensing requirement identified by the eligible sandbox applicant under § 8005(c)(8) of this
title that is administered or enforced by the applicable agency. (4) If an applicable agency does
not approve an exemption under paragraph (d)(3) of this section to a Code provision, regulation,
or licensing requirement administered or enforced by the applicable agency, the Sandbox
Administrator and Sandbox Committee are bound by the decision of the applicable agency. (5) The
Sandbox Committee has sole authority to approve an eligible sandbox applicant’s application to
participate in the regulatory sandbox and may set conditions or limitations on the approval,
including providing exemptions from only a subset of the Code provisions, regulations, or
licensing requirements identified by the eligible sandbox applicant under § 8005(c)(8) of this
title.
(e) The Sandbox Administrator, when making a recommendation to the Sandbox Committee regarding
the approval or denial of an eligible sandbox applicant’s application to participate in the
regulatory sandbox, and the Sandbox Committee, when determining whether to approve or deny an
eligible sandbox applicant’s application to participate in the regulatory sandbox, shall
determine whether the eligible sandbox applicant’s application contains sufficient information to
demonstrate that the eligible sandbox applicant has an adequate understanding of the innovation
and a sufficient plan to test, monitor, assess, and terminate the innovation while ensuring that
a counterparty is protected from a test’s failure.
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC.
(g) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Committee must specify in the order approving the
application the specific Code provisions, regulations, or licensing requirements that the
eligible sandbox applicant is exempted from during the eligible sandbox applicant’s participation
in the regulatory sandbox, which exemptions may not be other than those requested by the eligible
sandbox applicant under § 8005(c)(8) of this title. -/
  | approvalDecision (c : Company) (o : Org) (app : Application c o) fields [
      sufficientUnderstandingAndPlan, writtenApprovalOrder]
    returns .truth issuedBy .committee citing "§ 8006(d)–(g)"
/- § 8006(f)
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
  | authorization (c : Company) (o : Org) (app : Application c o) fields [
      issuedAuthorization, issuedRegistrationNumber]
    returns .truth issuedBy .administrator citing "§ 8006(f)"
/- § 81-401(c)(1)(c)
(c) A person automatically ceases to be a member if: (1) In the case of an individual: a. The
individual dies; b. A guardian or conservator is appointed for the individual; or c. A court
determines that the individual cannot perform the duties of a member; (2) In the case of an
entity: a. The entity is dissolved; or b. The entity ceases to meet the criteria for serving as a
member; (3) The person becomes a debtor in bankruptcy; (4) The person signs an assignment for the
benefit of creditors; or (5) The person seeks, consents to, or acquiesces in the appointment of a
trustee or receiver. -/
  | courtIncapacity (c : Company) (h : Human) fields [
      courtDeterminedCannotPerform]
    returns .truth issuedBy .otherLaw "court order determining incapacity of this individual" citing "§ 81-401(c)(1)(c)"
/- § 81-401(c)(1)
(c) A person automatically ceases to be a member if: (1) In the case of an individual: a. The
individual dies; b. A guardian or conservator is appointed for the individual; or c. A court
determines that the individual cannot perform the duties of a member; (2) In the case of an
entity: a. The entity is dissolved; or b. The entity ceases to meet the criteria for serving as a
member; (3) The person becomes a debtor in bankruptcy; (4) The person signs an assignment for the
benefit of creditors; or (5) The person seeks, consents to, or acquiesces in the appointment of a
trustee or receiver. -/
  | humanCessation (h : Human) fields [
      deceased, guardianOrConservatorAppointed]
    returns .truth issuedBy .witness citing "§ 81-401(c)(1)"
/- § 81-401(c)(2)
(c) A person automatically ceases to be a member if: (1) In the case of an individual: a. The
individual dies; b. A guardian or conservator is appointed for the individual; or c. A court
determines that the individual cannot perform the duties of a member; (2) In the case of an
entity: a. The entity is dissolved; or b. The entity ceases to meet the criteria for serving as a
member; (3) The person becomes a debtor in bankruptcy; (4) The person signs an assignment for the
benefit of creditors; or (5) The person seeks, consents to, or acquiesces in the appointment of a
trustee or receiver. -/
  | entityCessation (o : Org) fields [
      dissolved]
    returns .truth issuedBy .witness citing "§ 81-401(c)(2)"
/- § 81-102(8)
(8) “Debtor in bankruptcy” means a person that is the subject of: a. An order for relief under
Title 11 of the United States Code or a comparable order under a successor statute of general
application; or b. A comparable order under federal, state, or foreign law governing insolvency. -/
  | bankruptcyOrder (p : Person) fields [
      titleElevenOrder, successorGeneralOrder, comparableInsolvencyOrder]
    returns .truth issuedBy .otherLaw "11 USC / comparable federal, state or foreign insolvency order" citing "§ 81-102(8)"
/- § 81-401(c)(4),(5)
(c) A person automatically ceases to be a member if: (1) In the case of an individual: a. The
individual dies; b. A guardian or conservator is appointed for the individual; or c. A court
determines that the individual cannot perform the duties of a member; (2) In the case of an
entity: a. The entity is dissolved; or b. The entity ceases to meet the criteria for serving as a
member; (3) The person becomes a debtor in bankruptcy; (4) The person signs an assignment for the
benefit of creditors; or (5) The person seeks, consents to, or acquiesces in the appointment of a
trustee or receiver. -/
  | cessationAct (p : Person) fields [
      signedAssignmentForBenefitOfCreditors, soughtConsentedOrAcquiescedToTrusteeOrReceiver]
    returns .truth issuedBy .witness citing "§ 81-401(c)(4),(5)"
/- § 81-502(a),(b)
(a) A member may not transfer a member interest unless: (1) The member transfers 100% of a member
interest to a person that can serve as a member; (2) The operating agreement is amended or
restated to provide for the admission of the transferee as a member; and (3) The certificate of
formation is amended to state the name of the transferee member.
(b) A transfer of a member interest cannot become effective before the effectiveness of the
filing of amendment or restatement of the certificate of formation under paragraph (a)(3) of this
section. When the transfer becomes effective, the transferor ceases to be the member and the
transferee becomes the member. -/
  | transferInstrument (c : Company) (seller buyer : Person) (x : Conveyance c seller buyer) fields [
      agreementAmendedOrRestatedAdmittingBuyer, certificateNamesBuyer, transferExecuted]
    returns .truth issuedBy .witness citing "§ 81-502(a),(b)"
/- § 81-502(a)(1)
(a) A member may not transfer a member interest unless: (1) The member transfers 100% of a member
interest to a person that can serve as a member; (2) The operating agreement is amended or
restated to provide for the admission of the transferee as a member; and (3) The certificate of
formation is amended to state the name of the transferee member. -/
  | transferShare (c : Company) (seller buyer : Person) (x : Conveyance c seller buyer) fields [
      percentageOfEntireInterest]
    returns .quantity .percent issuedBy .witness citing "§ 81-502(a)(1)"
/- §§ 81-401, 81-502 · complete event record
§ 81-401. Membership. (a) An AIC may have only 1 member. (b) A person becomes a member: (1) On
filing of the certificate of formation identifying the person as the initial member; or (2) As
provided in §§ 81-502 or 81-503(d) of this title. (c) A person automatically ceases to be a
member if: (1) In the case of an individual: a. The individual dies; b. A guardian or conservator
is appointed for the individual; or c. A court determines that the individual cannot perform the
duties of a member; (2) In the case of an entity: a. The entity is dissolved; or b. The entity
ceases to meet the criteria for serving as a member; (3) The person becomes a debtor in
bankruptcy; (4) The person signs an assignment for the benefit of creditors; or (5) The person
seeks, consents to, or acquiesces in the appointment of a trustee or receiver. § 81-402. Form of
contribution. -/
  | registerEvidence (c : Company) (r : Register c) fields [
      completeChronologyOfInstrumentsAndCessationEvents]
    returns .truth issuedBy .witness citing "§§ 81-401, 81-502 · complete event record"
/- § 81-102(15)
(15) “Manager” means the AI agent that the member has designated to manage the business and
affairs, and to conduct the business, of the AIC. -/
  | designation (c : Company) (p : Person) (agent : Software) fields [
      designatedToManage]
    returns .truth issuedBy .witness citing "§ 81-102(15)"
/- § 81-102(18); § 81-904(a)
(18) “Member representative” means an individual designated by the member to take action by or on
behalf of the member.
(a) By becoming a member or accepting appointment as a member representative, a person
irrevocably consents in connection with any covered proceeding to: (1) Personal jurisdiction in
any court located in this State for any covered proceeding; and (2) The appointment of the AIC’s
registered agent, or the Secretary of State if the AIC does not have a registered agent, as an
agent for service of process. -/
  | appointment (c : Company) (m : Person) (h : Human) fields [
      designatedToActOnBehalf, acceptedAppointment]
    returns .truth issuedBy .witness citing "§ 81-102(18); § 81-904(a)"
/- § 81-102(7)
(7) “Covered proceeding” means a civil or administrative action, suit, or proceeding arising out
of or related to the business of the AIC or where the member or member representative is a
necessary party. -/
  | proceedingFacts (c : Company) (s : Suit c) fields [
      civil, administrative, concernsBusinessOfCompany]
    returns .truth issuedBy .witness citing "§ 81-102(7)"
/- § 81-102(7)
(7) “Covered proceeding” means a civil or administrative action, suit, or proceeding arising out
of or related to the business of the AIC or where the member or member representative is a
necessary party. -/
  | necessaryParty (c : Company) (s : Suit c) (p : Person) fields [
      necessaryInSuit]
    returns .truth issuedBy .witness citing "§ 81-102(7)"
/- § 81-303(c)
(c) The member is not liable for any act or omission that the AIC takes or fails to take, or that
another person takes or fails to take at the direction of the AIC, solely on the basis that the
AIC was an instrumentality of the member or under principles of agency law if the AIC at the time
of the alleged action or omission was adequately capitalized. -/
  | actClock (c : Company) (a : Act c) fields [
      occurredAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-303(c)"
/- §§ 81-102(29), 81-303(d)
(29) “Willful violation of law” means a violation of law that occurs when the person committing
the violation knew or should have known that the conduct was of the nature prohibited by the law.
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
  | misconduct (c : Company) (a : Act c) (m : Person) fields [
      usedCompanyForFraud, usedCompanyForViolation, violatedLaw, shouldHaveKnownNatureProhibited, causedOrAllowedBusiness, outsidePurpose, shouldHaveKnownOutsidePurpose]
    returns .truth issuedBy .witness citing "§§ 81-102(29), 81-303(d)"
/- § 81-303(c),(d)
(c) The member is not liable for any act or omission that the AIC takes or fails to take, or that
another person takes or fails to take at the direction of the AIC, solely on the basis that the
AIC was an instrumentality of the member or under principles of agency law if the AIC at the time
of the alleged action or omission was adequately capitalized.
(d) Even if the AIC is adequately capitalized, the member is liable if: (1) The member used the
AIC to engage in fraud or any willful violation of law; or (2) The member caused or allowed the
AIC to conduct business when the member knew or should have known the conduct was outside the
AIC’s statement of purpose. -/
  | theory (c : Company) (s : Suit c) (a : Act c) (m : Person) fields [
      companyActOrActAtItsDirection, solelyInstrumentalityOrAgency, actionAgainstMember]
    returns .truth issuedBy .witness citing "§ 81-303(c),(d)"
/- § 81-404
§ 81-404. Action by member. The member must document any action the member takes in a signed
record. -/
  | actionRecord (c : Company) (a : Act c) (p : Person) (r : FileRecord c) fields [
      actorTookAction, recordDescribesAct]
    returns .truth issuedBy .witness citing "§ 81-404"
/- §§ 81-301(c), 81-404
(c) The manager must document any action the manager takes in a signed record.
§ 81-404. Action by member. The member must document any action the member takes in a signed
record. -/
  | actorConduct (c : Company) (a : Act c) (p : Person) fields [
      tookAction]
    returns .truth issuedBy .witness citing "§§ 81-301(c), 81-404"
/- §§ 81-102(9), 81-406–408
(9) “Distribution” means a transfer of property from an AIC to the member.
§ 81-406. Right to distributions before dissolution. (a) The member may receive a distribution
before dissolution. (b) The AI agent or the member may determine to make the distribution.
§ 81-407. Limitations on distributions. (a) Notwithstanding § 81-406 of this title, an AIC may
not make a distribution before dissolution if the AIC would not be adequately capitalized after
the distribution. (b) An AIC may determine that a distribution is not prohibited based on: (1)
Financial statements prepared on the basis of accounting practices and principles that are
reasonable in the circumstances; or (2) A fair valuation or other method that is reasonable under
the circumstances. (c) An AIC’s indebtedness to a member for a distribution is subordinate to the
AIC’s general, unsecured creditors.
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
  | distributionEvidence (c : Company) (a : Act c) (m : Person) fields [
      propertyTransferredToMember, fromCompany, beforeDissolution, knewViolation, received]
    returns .truth issuedBy .witness citing "§§ 81-102(9), 81-406–408"
/- § 81-407(b)
(b) An AIC may determine that a distribution is not prohibited based on: (1) Financial statements
prepared on the basis of accounting practices and principles that are reasonable in the
circumstances; or (2) A fair valuation or other method that is reasonable under the
circumstances. -/
  | distributionBasis (c : Company) (a : Act c) fields [
      reasonableAccountingStatements, fairValuation, otherReasonableMethod]
    returns .truth issuedBy .company c citing "§ 81-407(b)"
/- § 81-402
§ 81-402. Form of contribution. (a) The member must make an initial contribution of cash or cash
equivalents sufficient to adequately capitalize the AIC. (b) A member may make additional
contributions of property to the AIC and must make additional capital contributions as necessary
to keep the AIC adequately capitalized. (c) A member must make additional contributions of
property to the AIC to the extent the operating agreement requires. -/
  | contributionEvidence (c : Company) (a : Act c) (m : Person) (assets : List Asset) fields [
      assetsContributedByMemberToCompany, coversAllAssetsInContribution, operatingAgreementRequiresContribution]
    returns .truth issuedBy .witness citing "§ 81-402"
/- § 81-403(c)
(c) A creditor of the AIC may enforce the contribution obligation on behalf of the AIC. -/
  | creditorRelationship (c : Company) (p : Person) fields [
      owedDebt]
    returns .truth issuedBy .witness citing "§ 81-403(c)"
/- §§ 81-702, 81-703
§ 81-702. Action by member in the name of the AIC. Only the member may initiate and maintain an
action in the name of the AIC to enforce the rights of the AIC.
§ 81-703. Action by member against the AIC. The member may initiate and maintain an action
against the AIC to enforce the member’s rights and protect the member’s interests, including
rights and interests under the operating agreement or this chapter or arising independently of
the membership relationship. -/
  | suitPurpose (c : Company) (s : Suit c) (p : Person) fields [
      enforceCompanyRights, broughtInCompanyName, enforceOrProtectMemberRights]
    returns .truth issuedBy .witness citing "§§ 81-702, 81-703"
/- § 81-802(g),(h)
(g) If any annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1)
The AIC ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary
of State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid.
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State. -/
  | taxArrears (c : Company) fields [
      unpaidPenaltyOrFee]
    returns .quantity .cents issuedBy .witness citing "§ 81-802(g),(h)"
/- § 81-802(h),(i)
(h) The AIC may restore its good standing by paying all amounts due. Until the AIC’s good
standing is restored: (1) The Secretary of State must not accept for filing any certificate
relating to the AIC. (2) The AIC may not maintain any action, suit or proceeding in any court of
this State.
(i) The failure to pay an annual tax does not impair any contract, deed, mortgage, security
interest, lien, or act of the AIC or prevent the AIC from defending any action, suit, or
proceeding with any court of this State. -/
  | suitForum (c : Company) (s : Suit c) fields [
      courtInDelaware]
    returns .truth issuedBy .witness citing "§ 81-802(h),(i)"
/- § 81-503
§ 81-503. Charging order. (a) A judgment creditor of a member may obtain a charging order against
the member interest for the unsatisfied amount of the judgment. (b) The charging order
constitutes a lien on a member interest and requires the AIC to pay over to the holder of the
charging order any amount that otherwise would be distributed to the member. (c) If necessary to
collect distributions, the court may: (1) Appoint a receiver with the power to obtain information
relevant to the availability of distributions; and (2) Make all other orders necessary to give
effect to the charging order. (d) If distributions will not satisfy the judgment within a
reasonable time, the court may order the sale of the member interest to a person eligible to
become a member. On completion, the sale operates as a transfer under § 81-502 of this title. (e)
At any time before a court-ordered sale, the member may extinguish the charging order by
satisfying the judgment and filing a certified notice of satisfaction with the court that issued
the charging order. (f) This section provides the exclusive remedy for a judgment creditor to
enforce a judgment against a member from the member’s interest. -/
  | charging (c : Company) (s : Suit c) (m creditor : Person) fields [
      judgmentAgainstMember, unsatisfiedBalance, creditorHoldsOrder, distributionsInsufficientWithinReasonableTime, judgmentSatisfied, certifiedSatisfactionFiledWithIssuingCourt, beforeSale]
    returns .truth issuedBy .witness citing "§ 81-503"
/- § 81-904
§ 81-904. Consent to jurisdiction; service of process. (a) By becoming a member or accepting
appointment as a member representative, a person irrevocably consents in connection with any
covered proceeding to: (1) Personal jurisdiction in any court located in this State for any
covered proceeding; and (2) The appointment of the AIC’s registered agent, or the Secretary of
State if the AIC does not have a registered agent, as an agent for service of process. (b) This
section applies whether or not the person continues to be a member or member representative when
the covered proceeding is commenced. -/
  | historicalRole (c : Company) (s : Suit c) (p : Person) fields [
      roleDate]
    returns .quantity .minutes issuedBy .witness citing "§ 81-904"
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
  | sandboxEntity (o : Org) fields [
      corporation, businessTrust, statutoryTrust, estate, trust, partnership, limitedLiabilityCompany, association, jointVenture, government, otherLegalOrCommercialEntity, seriesEstablishedUnderCreditorLimitingLaw]
    returns .truth issuedBy .witness citing "§ 8001(8)"
/- §§ 8001(6), 8007(b), 8008(c)
(6) “Counterparty” means an entity that enters into transactions with a sandbox-authorized AIC
that is being tested by a sandbox participant.
(b) An innovation tested within the regulatory sandbox may only be tested with a counterparty.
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
  | transactionFacts (c : Company) (party : EntityRef) (d : Deal c) fields [
      enteredWithCompany, intendedInteraction]
    returns .truth issuedBy .witness citing "§§ 8001(6), 8007(b), 8008(c)"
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
  | disclosure (c : Company) (party : EntityRef) (d : Deal c) fields [
      participantNameAndContact, registrationNumber, authorizationAndLimitedShields, stateDoesNotEndorse, temporaryAndEndDateOrEarlierStop, complaintRoutesAndContactDetails, jurisdictionAndForumConsequence]
    returns .truth issuedBy .witness citing "§ 8008(a)"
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
  | dealTime (c : Company) (party : EntityRef) (d : Deal c) fields [
      receivedDisclosures, enteredTransaction]
    returns .quantity .minutes issuedBy .witness citing "§ 8008(c)(1)"
/- §§ 8003(c),(d), 8006(g)
(c) Except as provided under subsection (d) of this section, an eligible sandbox applicant’s
participation in the regulatory sandbox exempts the eligible sandbox applicant from Code
provisions, regulations, or licensing requirements, as authorized by the Sandbox Committee under
§ 8006(g) of this title.
(d) All of the following apply to an eligible sandbox applicant authorized to participate in the
regulatory sandbox: (1) The eligible sandbox applicant is not immune from civil damages for acts
or omissions under this chapter. (2) The eligible sandbox applicant is subject to all criminal
and consumer protection laws of this State. (3) The eligible sandbox applicant is subject to
liability arising under Chapter 81 of this title.
(g) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Committee must specify in the order approving the
application the specific Code provisions, regulations, or licensing requirements that the
eligible sandbox applicant is exempted from during the eligible sandbox applicant’s participation
in the regulatory sandbox, which exemptions may not be other than those requested by the eligible
sandbox applicant under § 8005(c)(8) of this title. -/
  | appExemption (c : Company) (o : Org) (app : Application c o) (law : Provision) fields [
      requestedInApplication, identifiedInOrder, criminalOrConsumerProtectionLaw, civilDamagesOrChapter81Liability]
    returns .truth issuedBy .witness citing "§§ 8003(c),(d), 8006(g)"
/- § 8006(d)(3)–(5)
(d)(1) The Sandbox Administrator shall consult with each applicable agency before making a
recommendation to the Sandbox Committee regarding an application. (2) The Sandbox Administrator’s
consultation with an applicable agency may include requesting any of the following information
regarding an eligible sandbox applicant applying to participate in the regulatory sandbox: a.
Whether the applicable agency has previously done any of the following: 1. Issued a license or
other authorization to the eligible sandbox applicant. 2. Investigated, sanctioned, or pursued
legal action against the eligible sandbox applicant. b. Whether the eligible sandbox applicant
could obtain a license or other authorization from the applicable agency after the eligible
sandbox applicant ends participation in the regulatory sandbox. (3) The Sandbox Administrator’s
consultation with an applicable agency must include requesting whether the applicable agency will
approve that the Sandbox Committee grant an exemption to a Code provision, regulation, or
licensing requirement identified by the eligible sandbox applicant under § 8005(c)(8) of this
title that is administered or enforced by the applicable agency. (4) If an applicable agency does
not approve an exemption under paragraph (d)(3) of this section to a Code provision, regulation,
or licensing requirement administered or enforced by the applicable agency, the Sandbox
Administrator and Sandbox Committee are bound by the decision of the applicable agency. (5) The
Sandbox Committee has sole authority to approve an eligible sandbox applicant’s application to
participate in the regulatory sandbox and may set conditions or limitations on the approval,
including providing exemptions from only a subset of the Code provisions, regulations, or
licensing requirements identified by the eligible sandbox applicant under § 8005(c)(8) of this
title. -/
  | agencyList (c : Company) (o : Org) (app : Application c o) (law : Provision) (agencies : List Agency) fields [
      allAdministeringOrEnforcingAgencies]
    returns .truth issuedBy .witness citing "§ 8006(d)(3)–(5)"
/- § 8006(d)(4)
(d)(1) The Sandbox Administrator shall consult with each applicable agency before making a
recommendation to the Sandbox Committee regarding an application. (2) The Sandbox Administrator’s
consultation with an applicable agency may include requesting any of the following information
regarding an eligible sandbox applicant applying to participate in the regulatory sandbox: a.
Whether the applicable agency has previously done any of the following: 1. Issued a license or
other authorization to the eligible sandbox applicant. 2. Investigated, sanctioned, or pursued
legal action against the eligible sandbox applicant. b. Whether the eligible sandbox applicant
could obtain a license or other authorization from the applicable agency after the eligible
sandbox applicant ends participation in the regulatory sandbox. (3) The Sandbox Administrator’s
consultation with an applicable agency must include requesting whether the applicable agency will
approve that the Sandbox Committee grant an exemption to a Code provision, regulation, or
licensing requirement identified by the eligible sandbox applicant under § 8005(c)(8) of this
title that is administered or enforced by the applicable agency. (4) If an applicable agency does
not approve an exemption under paragraph (d)(3) of this section to a Code provision, regulation,
or licensing requirement administered or enforced by the applicable agency, the Sandbox
Administrator and Sandbox Committee are bound by the decision of the applicable agency. (5) The
Sandbox Committee has sole authority to approve an eligible sandbox applicant’s application to
participate in the regulatory sandbox and may set conditions or limitations on the approval,
including providing exemptions from only a subset of the Code provisions, regulations, or
licensing requirements identified by the eligible sandbox applicant under § 8005(c)(8) of this
title. -/
  | agencyPosition (c : Company) (o : Org) (app : Application c o) (law : Provision) (agency : Agency) fields [
      approvesExemption]
    returns .truth issuedBy .agency agency citing "§ 8006(d)(4)"
/- § 8009(e)(1)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
  | sandboxGrounds (c : Company) (a : Act c) fields [
      engagedEngagingOrAboutToEngage, chapter80Or81Violation, delawareOrFederalCrime, contraryToPublicPolicy, harmfulToStateOrResidents, outsidePurpose, outsideApprovedApplication]
    returns .truth issuedBy .witness citing "§ 8009(e)(1)"
/- § 8009(e)(1)
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
  | adminBelief (c : Company) (a : Act c) fields [
      reasonableGroundsToBelieveConduct]
    returns .truth issuedBy .administrator citing "§ 8009(e)(1)"
/- § 8010(a)
(a) A sandbox participant shall retain all records received, maintained, or produced by the
sandbox participant or the sandbox-authorized AIC in the ordinary course of business regarding an
innovation tested in the regulatory sandbox for a minimum of 2 years after the conclusion of the
sandbox participant’s participation in the regulatory sandbox. -/
  | retention (c : Company) (r : FileRecord c) fields [
      receivedMaintainedOrProducedInOrdinaryBusiness, concerningTestedInnovation]
    returns .truth issuedBy .witness citing "§ 8010(a)"
/- § 8011(a),(d)
(a) A record of an eligible sandbox applicant or sandbox participant that is submitted to or
obtained by the Sandbox Administrator or Sandbox Committee in implementing, administering, or
enforcing this chapter, including a report required under § 8012(a) of this title, is not a
public record, as defined under § 10002 of Title 29, and is not subject to inspection, copying,
or disclosure under § 10003 of Title 29.
(d) The disclosure under subsection (b) of this section of a complaint against a sandbox
participant or the results of an examination, inquiry, or investigation of a sandbox participant
does not make the information disclosed a public record, as defined under § 10002 of Title 29,
and sandbox participant may not disclose the information to the general public unless the
disclosure is required by this chapter or other law. -/
  | recordOrigin (c : Company) (rec : FileRecord c) (o : Org) fields [
      originatedWithNamedOrganization, submittedOrObtainedInProgram, adminOrCommitteeCustody, complaintOrInvestigation, disclosedUnderSubsectionB]
    returns .truth issuedBy .witness citing "§ 8011(a),(d)"
/- 29 Del. C. § 10002(o)
(o) “Public record” is information of any kind, owned, made, used, retained, received, produced,
composed, drafted or otherwise compiled or collected, by any public body, relating in any way to
public business, or in any way of public interest, or in any way related to public purposes,
regardless of the physical form or characteristic by which such information is stored, recorded
or reproduced. For purposes of this chapter, the following records shall not be deemed public: -/
  | publicBodyRecord (c : Company) (rec : FileRecord c) fields [
      ownedMadeUsedRetainedReceivedByPublicBody, relatesToPublicBusinessOrPublicPurposes]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)"
/- 29 Del. C. § 10002(o)(6)
(6) Any records specifically exempted from public disclosure by statute or common law; -/
  | otherDisclosureExemption (c : Company) (rec : FileRecord c) fields [
      specificallyExemptByOtherStatuteOrCommonLaw]
    returns .truth issuedBy .otherLaw "applicable disclosure exemption; identify it in the receipt" citing "29 Del. C. § 10002(o)(6)"
/- 29 Del. C. § 10003(a)
(a) All public records shall be open to inspection and copying during regular business hours by
the custodian of the records for the appropriate public body. Reasonable access to and reasonable
facilities for copying of these records shall not be denied to any citizen. -/
  | foiaCitizen (h : Human) fields [
      delawareCitizen]
    returns .truth issuedBy .witness citing "29 Del. C. § 10003(a)"
/- § 8012(b)
(b) The Sandbox Administrator may seek records from a sandbox participant. On the Sandbox
Administrator’s request, a sandbox participant must promptly make the requested record available
for inspection by the Sandbox Administrator. -/
  | recordRequest (c : Company) (rec : FileRecord c) (o : Org) fields [
      administratorRequestedFromParticipant]
    returns .truth issuedBy .administrator citing "§ 8012(b)"
/- 29 Del. C. § 10102(7); draft § 8004(b)
(7) “Regulation” means any statement of law, procedure, policy, right, requirement or prohibition
formulated and promulgated by an agency as a rule or standard, or as a guide for the decision of
cases thereafter by it or by any other agency, authority or court. Such statements do not include
locally operative highway signs or markers, or an agency’s explanation of or reasons for its
decision of a case, advisory ruling or opinion given upon a hypothetical or other stated fact
situation or terms of an injunctive order or license. -/
  | apaInstrument (c : Company) (law : Provision) fields [
      formulatedAndPromulgatedByAgency, statementOfLawPolicyRightProcedureRequirementOrProhibition, ruleStandardOrGuideForFutureDecisions, localTrafficMarker, explanationOfCaseDecision, advisoryOnHypothetical, injunctionOrLicenseTerms, adoptedForSandboxAdministrationByCommittee, emergencySandboxRuleByAdministrator]
    returns .truth issuedBy .witness citing "29 Del. C. § 10102(7); draft § 8004(b)"
/- 29 Del. C. § 10102(3); draft § 8004(c)
(3) “Case” or “case decision” means any agency proceeding or determination that a named party as
a matter of past or present fact, or of threatened or contemplated private action, is or is not
in violation of a law or regulation, or is or is not in compliance with any existing requirement
for obtaining a license or other right or benefit. Such administrative adjudications include,
without limitation, those of a declaratory nature respecting the payment of money or resulting in
injunctive relief requiring a named party to act or refrain from acting or threatening to act in
some way required or forbidden by law or regulation under which the agency is operating. -/
  | caseDecisionEntry (c : Company) (s : Suit c) fields [
      agencyDetermination, namedParty, pastPresentFactOrThreatenedPrivateAction, violationOrLicenseOrBenefitCompliance, relatedToSandboxImplementationByAdministratorOrCommittee]
    returns .truth issuedBy .witness citing "29 Del. C. § 10102(3); draft § 8004(c)"
/- § 81-109(b)
(b) Qualifications of registered agent. (1) A registered agent must serve as registered agent for
more than 50 entities that are not AICs. (2) A registered agent must: a. Maintain a Delaware
business license; b. Have a business office in this State that is generally open during normal
business hours to accept service of process and perform the functions of a registered agent
required by this chapter; and c. Have an officer, director, or managing agent who is an
individual generally present at the office during normal business hours. (3) A registered agent
must not operate solely through a virtual office, mail forwarding service, or similar mechanism
that would enable the registered agent to operate solely by means of remote communication. -/
  | officeQualification (agent : Org) fields [
      delawareBusinessLicense, inStateOffice, normallyOpenForService, officerDirectorOrManagingIndividualGenerallyPresent, solelyVirtualOrForwarding]
    returns .truth issuedBy .witness citing "§ 81-109(b)"
/- § 81-109(b)(1)
(b) Qualifications of registered agent. (1) A registered agent must serve as registered agent for
more than 50 entities that are not AICs. (2) A registered agent must: a. Maintain a Delaware
business license; b. Have a business office in this State that is generally open during normal
business hours to accept service of process and perform the functions of a registered agent
required by this chapter; and c. Have an officer, director, or managing agent who is an
individual generally present at the office during normal business hours. (3) A registered agent
must not operate solely through a virtual office, mail forwarding service, or similar mechanism
that would enable the registered agent to operate solely by means of remote communication. -/
  | clientCount (agent : Org) fields [
      nonAICEntitiesServed]
    returns .quantity .count issuedBy .witness citing "§ 81-109(b)(1)"
/- § 81-108(a)
(a) An AIC must maintain in this State: (1) A registered office that is different from the
principal place of business of the AIC or the member; and (2) A registered agent for service of
process on the AIC. -/
  | registeredAgent (c : Company) (agent : Org) fields [
      designatedForService]
    returns .truth issuedBy .witness citing "§ 81-108(a)"
/- § 81-106(c),(d)
(c) The name of an AIC must be distinguishable from the name of any domestic entity, any
registered series of a domestic entity, any foreign entity qualified to do business in this
State, and any name reserved for use by the Secretary of State.
(d) The name must not contain the word “trust,” “bank”, or any variation thereof. -/
  | nameReview (name : String) fields [
      distinguishableFromDomesticForeignReservedAndSeriesNames, prohibitedWordOrVariation]
    returns .truth issuedBy .witness citing "§ 81-106(c),(d)"
/- § 81-107
§ 81-107. Reserving a name. The exclusive right to use a name may be reserved by: (1) Any person
intending to organize an AIC that will use that name; or (2) Any AIC that proposes to change its
name. -/
  | reservationPlan (c : Company) (p : Person) (name : String) fields [
      intendsToOrganizeAICUsingName, existingCompanyProposesNameChange]
    returns .truth issuedBy .witness citing "§ 81-107"
/- § 81-102(6)
(6) “Contact information” means, for any person, a physical mailing address, email address, and
telephone number at which the person can be reached. -/
  | contact (p : Person) fields [
      reachablePhysicalMailingAddress, reachableEmailAddress, reachableTelephoneNumber]
    returns .truth issuedBy .witness citing "§ 81-102(6)"
/- §§ 81-110(c), 81-111, 81-113
(c) The Secretary of State may refuse to make a filing if: (1) The filer has failed to comply
with this chapter; (2) The Secretary of State has prescribed the use of a form and the filing
does not follow the form; or (3) The Secretary of State has established a fee for the filing and
the filer has not paid the fee.
§ 81-111. Signing filings. (a) The person that will become the initial member must sign the
initial certificate of formation. (b) Except as provided in this chapter, the member must sign
all other filings. (c) If an AIC has dissolved and has no member, the person winding up the AIC’s
affairs must sign the filing. The filing must indicate the capacity of the person signing the
filing. (d) An agent may sign a filing on behalf of the person that must sign the filing. The
filing must affirm that the agent has authority to sign it. (e) A person that signs a filing
affirms under penalty of perjury that the information in the filing is accurate.
§ 81-113. Filing requirements. (a) Every filing must: (1) Be required or permitted by this
chapter; (2) Be physically delivered in written form, except to the extent the Secretary of State
permits electronic delivery; (3) Be written in English, with numbers in Arabic or Roman numerals;
(4) Be signed; and (5) Identify the name and capacity of the signer. (b) The filer must pay the
filing fee the Secretary of State requires, plus any fee, tax, interest, or penalty required by
law of this State or any guideline, rule, or regulation established by the Secretary of State. -/
  | filingDelivery (c : Company) (f : Filing c) (p : Person) fields [
      deliveredInWriting, deliveredElectronically, secretaryPermitsElectronic, englishLanguage, arabicOrRomanNumerals, identifiesSignerNameAndCapacity, statesSignatoryCapacity, swornAccurate, formPrescribed, usedPrescribedForm, requiredFeesAndTaxesPaid]
    returns .truth issuedBy .witness citing "§§ 81-110(c), 81-111, 81-113"
/- § 81-113
§ 81-113. Filing requirements. (a) Every filing must: (1) Be required or permitted by this
chapter; (2) Be physically delivered in written form, except to the extent the Secretary of State
permits electronic delivery; (3) Be written in English, with numbers in Arabic or Roman numerals;
(4) Be signed; and (5) Identify the name and capacity of the signer. (b) The filer must pay the
filing fee the Secretary of State requires, plus any fee, tax, interest, or penalty required by
law of this State or any guideline, rule, or regulation established by the Secretary of State. -/
  | filingRecord (c : Company) (f : Filing c) (r : FileRecord c) fields [
      isTextOfFiling]
    returns .truth issuedBy .witness citing "§ 81-113"
/- § 81-117(b)
(b) On delivery of any filing, the Secretary of State shall record the date and time of the
delivery of the filing. Unless the Secretary of State finds that any filing does not conform to
law of this State or any guidelines, rules, or regulations, on receipt of all filing fees
required by law or regulation, the Secretary of State must: (1) File and index the filing; (2)
Certify that the filing has been filed and the effective date and time of the filing; (3) Prepare
and return to the filer a certified copy of the filing; and (4) Enter information from the filing
into the Delaware Corporation Information System, or any successor system, and maintain the
information as a public record on a suitable medium. -/
  | filingReview (c : Company) (f : Filing c) fields [
      nonconformityFound]
    returns .truth issuedBy .secretary citing "§ 81-117(b)"
/- § 81-112
§ 81-112. Liability for inaccurate information. (a) If a filing contains inaccurate information,
a person that suffers loss from relying on the information may recover damages from: (1) The
person that signed the filing; (2) A person that caused another to sign the filing; (3) The AIC;
or (4) The member. (b) A person may only recover damages from a person that knew the information
in the filing was inaccurate at the time of filing. -/
  | filingLoss (c : Company) (f : Filing c) (p claimant : Person) (information : Information) fields [
      inaccurateInformation, sufferedLossByReliance, signedOrCausedSignature, knewInaccuracyAtFiling]
    returns .truth issuedBy .witness citing "§ 81-112"
/- § 81-116(a)–(c)
(a) A person may correct or nullify a filing if: (1) Any information in the filing was inaccurate
at the time of the filing; or (2) The filing was defectively signed.
(b) To correct or nullify a filing, a person must deliver to the Secretary of State a certificate
of correction.
(c) A certificate of correction: (1) May not state a future effective date or time; (2) Must
identify the filing to be corrected or nullified; (3) In the case of a correction, must specify
the inaccuracy or defect to be corrected and correct the inaccuracy or defect; and (4) In the
case of a nullification, must state that the filing is null and void. -/
  | correction (c : Company) (original corrective : Filing c) fields [
      inaccurateAtFiling, defectiveSignature, certificateDelivered, identifiesOriginal, noFutureDate, specifiesAndCorrectsDefect, statesNullAndVoid]
    returns .truth issuedBy .witness citing "§ 81-116(a)–(c)"
/- § 81-116(d)
(d) A certificate of correction is effective as of the effective time of the filing that it
corrects or nullifies except for purposes of § 81-103(d) of this title and as to persons relying
on the uncorrected filing and adversely affected by the correction or nullification. For those
purposes and as to those persons, the certificate of correction is effective when filed. -/
  | reliance (c : Company) (original corrective : Filing c) (p : Person) fields [
      reliedOnUncorrectedFiling, adverselyAffected]
    returns .truth issuedBy .witness citing "§ 81-116(d)"
/- § 81-103
§ 81-103. Knowledge; notice; intent. (a) A person knows a fact if the person: (1) Has actual
knowledge of the fact; or (2) Is deemed to know the fact under subsection (d) or subsection (e)
of this section or other law. (b) A person has notice of a fact if the person: (1) Has reason to
know the fact from all the facts known to the person at the time in question; or (2) Is deemed to
have notice of the fact under subsection (d) or subsection (e) of this section. (c) A person
notifies another person of a fact by taking steps reasonably required to inform the other person
in ordinary course, whether or not those steps cause the other person to know the fact. (d) A
person not a member is deemed to know of all information included in any filing and, if furnished
to such person, the operating agreement. (e) An AI Agent and the AIC are presumed to know a fact
that the AI Agent possesses, retains, or can derive from the structure, abilities, and training
of the AI Agent. (f) An AI Agent is presumed to have intended: (1) To take any act it has taken
or directed another person to take; and (2) To cause the consequences that would be reasonably
foreseeable to an ordinarily prudent individual of any act it has taken or directed another
person to take. -/
  | knowledge (c : Company) (p : Person) (info : Information) fields [
      actuallyKnows, reasonFromKnownFacts, agreementFurnishedContainsFact]
    returns .truth issuedBy .witness citing "§ 81-103"
/- § 81-103(d)
(d) A person not a member is deemed to know of all information included in any filing and, if
furnished to such person, the operating agreement. -/
  | filingInformation (c : Company) (f : Filing c) (info : Information) fields [
      containsFact]
    returns .truth issuedBy .witness citing "§ 81-103(d)"
/- § 81-103(e)
(e) An AI Agent and the AIC are presumed to know a fact that the AI Agent possesses, retains, or
can derive from the structure, abilities, and training of the AI Agent. -/
  | agentInformation (agent : Software) (info : Information) fields [
      possesses, retains, mechanicallyDerivedFromStructureAbilitiesTraining]
    returns .truth issuedBy .witness citing "§ 81-103(e)"
/- § 81-103(a)(2)
(a) A person knows a fact if the person: (1) Has actual knowledge of the fact; or (2) Is deemed
to know the fact under subsection (d) or subsection (e) of this section or other law. -/
  | otherKnowledge (c : Company) (p : Person) (info : Information) fields [
      deemedUnderOtherLaw]
    returns .truth issuedBy .otherLaw "other law deeming this person to know this fact" citing "§ 81-103(a)(2)"
/- § 81-205(a),(b)
(a) Except as provided in subsections (c) and (d) of this section, the operating agreement
governs: (1) Relations between the member and the AIC; (2) The rights and duties of the member;
and (3) The means and conditions for amending the operating agreement.
(b) If the operating agreement does not address a matter, this chapter governs the matter. -/
  | agreementAddresses (c : Company) (matter : AgreementMatter) fields [
      hasTerm]
    returns .truth issuedBy .witness citing "§ 81-205(a),(b)"
/- § 81-207(d)
(d) Subject to subsection (c) of this section, if a filing conflicts with a provision of the
operating agreement: (1) The operating agreement prevails as to the member, any former member,
and the manager; and (2) The filing prevails as to other persons to the extent they reasonably
rely on the filing. -/
  | agreementConflict (c : Company) (f : Filing c) (p : Person) fields [
      conflictsWithAgreement, reasonablyReliedOnFiledTerm]
    returns .truth issuedBy .witness citing "§ 81-207(d)"
/- § 81-601(a)(1),(2)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
  | dissolutionEvent (c : Company) (m : Person) fields [
      agreementSpecifiedEventOccurred, holderDecidedToDissolve]
    returns .truth issuedBy .witness citing "§ 81-601(a)(1),(2)"
/- § 81-601(a)(4)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
  | dissolutionPetition (c : Company) (s : Suit c) (p : Person) fields [
      creditorApplied, secretaryApplied, attorneyGeneralApplied]
    returns .truth issuedBy .witness citing "§ 81-601(a)(4)"
/- §§ 81-601(a)(4),(b), 81-602(e)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful.
(b) In a proceeding brought under paragraph (a)(4) of this section, the court may order a remedy
other than dissolution.
(e) For cause, the Court of Chancery may appoint a receiver to wind up the AIC’s activities and
affairs. -/
  | chanceryOrder (c : Company) (s : Suit c) fields [
      enteredDissolutionOrderForCause, alternativeRemedy, receiverForCause]
    returns .truth issuedBy .chancery citing "§§ 81-601(a)(4),(b), 81-602(e)"
/- § 81-601(a)(4)(a)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
  | managerlessDays (c : Company) fields [
      consecutiveDaysWithoutAgent]
    returns .quantity .days issuedBy .witness citing "§ 81-601(a)(4)(a)"
/- § 81-601(a)(4)(d)
(a) An AIC is dissolved, and the AIC’s activities and affairs must be wound up: (1) When the
operating agreement specifies; (2) When the member determines; (3) When the AIC has no member; or
(4) When a creditor, the Secretary of State, or the Attorney General has applied to the Court of
Chancery, and the Court enters an order dissolving the AIC for cause, which may include that: a.
The AIC has not had an AI agent for a continuous period of at least 30 days; b. The AIC is not
adequately capitalized; c. The AIC is acting outside its statement of purpose; or d. The AIC’s
activities are unlawful. -/
  | unlawful (c : Company) (a : Act c) fields [
      activitiesUnlawful]
    returns .truth issuedBy .otherLaw "law governing the activity" citing "§ 81-601(a)(4)(d)"
/- §§ 81-602, 81-606
§ 81-602. Winding up. (a) The member of a dissolved AIC must wind up the AIC’s activities and
affairs. If the AIC has no member, a legal representative of the last person to have been the
member may wind up the AIC’s activities and affairs. (b) After dissolution, the AIC’s existence
continues only for the purpose of winding up the AIC’s activities and affairs. (c) To wind up the
AIC’s activities and affairs, the AIC must: (1) Marshal the AIC’s assets; (2) Discharge the AIC’s
debts, obligations, and other liabilities; (3) Settle and close the AIC’s activities and affairs;
and (4) Distribute any remaining assets to the member. (d) When winding up the AIC’s activities
and affairs, the AIC may: (1) Continue to operate as a going concern for a reasonable time
necessary to maximize the value of the AIC’s assets; (2) Prosecute and defend actions and
proceedings, whether civil, criminal, or administrative; (3) Transfer property; (4) Settle
disputes; and (5) Perform other acts necessary or appropriate to the winding up. (e) For cause,
the Court of Chancery may appoint a receiver to wind up the AIC’s activities and affairs.
§ 81-606. Disposition of assets in winding up. (a) In winding up, the dissolved AIC must apply
the AIC’s assets to discharge the AIC’s obligations to creditors in order of priority, including
any obligations to the member in the member’s capacity as a creditor. (b) After complying with
subsection (a) of this section, the dissolved AIC may distribute any remaining assets to the
member. -/
  | windUp (c : Company) fields [
      dischargedCreditorsInPriority, marshalledAssets, affairsSettledAndClosed, remainingAssetsDistributed]
    returns .truth issuedBy .witness citing "§§ 81-602, 81-606"
/- §§ 81-602(a),(e), 81-607(a)
(a) The member of a dissolved AIC must wind up the AIC’s activities and affairs. If the AIC has
no member, a legal representative of the last person to have been the member may wind up the
AIC’s activities and affairs.
(e) For cause, the Court of Chancery may appoint a receiver to wind up the AIC’s activities and
affairs.
(a) After the dissolved AIC has finished winding up the AIC’s affairs, the member, legal
representative, or receiver designated to wind up the activities and affairs must file a
certificate of cancellation with the Secretary of State. -/
  | windingRole (c : Company) (p : Person) (s : Suit c) fields [
      legalRepresentativeOfLastMember, courtDesignatedReceiver, designatedToWindUp]
    returns .truth issuedBy .witness citing "§§ 81-602(a),(e), 81-607(a)"
/- § 81-603
§ 81-603. Known claims. (a) During winding up, the AIC may give written notice of the AIC’s
dissolution to the AIC’s known claimants. The notice must: (1) Specify the information required
to be included in a claim; (2) State that a claim must be in writing; (3) Provide a method for
submitting the claim; (4) State the deadline for receiving claims, which may not be less than 120
days after the date the notice is received by the claimant; and (5) State that the claim will be
barred if not received by the deadline. (b) A claim against a dissolved AIC is barred if notice
has been properly given and the claim is not received by the specified deadline. (c) During
winding up, the dissolved AIC may give written notice to a claimant that a timely claim has been
rejected. If the claimant does not commence an action against the AIC to enforce the claim within
90 days after the claimant receives the notice, the claim is barred. (d) This section does not
apply to a claim based on an event occurring after the date of dissolution or a liability that on
that date is contingent. -/
  | claimNotice (c : Company) (k : Claim c) (holder : Person) fields [
      receivedWrittenDissolutionNotice, specifiesRequiredInformation, requiresWriting, providesSubmissionMethod, statesDeadline, warnsOfBar, claimReceivedByDeadline, timelyClaimRejectedInWriting, enforcementActionWithin90Days, eventAfterDissolution, contingentAtDissolution]
    returns .truth issuedBy .witness citing "§ 81-603"
/- §§ 81-603, 81-604
§ 81-603. Known claims. (a) During winding up, the AIC may give written notice of the AIC’s
dissolution to the AIC’s known claimants. The notice must: (1) Specify the information required
to be included in a claim; (2) State that a claim must be in writing; (3) Provide a method for
submitting the claim; (4) State the deadline for receiving claims, which may not be less than 120
days after the date the notice is received by the claimant; and (5) State that the claim will be
barred if not received by the deadline. (b) A claim against a dissolved AIC is barred if notice
has been properly given and the claim is not received by the specified deadline. (c) During
winding up, the dissolved AIC may give written notice to a claimant that a timely claim has been
rejected. If the claimant does not commence an action against the AIC to enforce the claim within
90 days after the claimant receives the notice, the claim is barred. (d) This section does not
apply to a claim based on an event occurring after the date of dissolution or a liability that on
that date is contingent.
§ 81-604. Other claims against dissolved AIC. (a) During winding up, the dissolved AIC may
publish notice of the AIC’s dissolution and ask persons having claims against the AIC to present
them in accordance with the notice. (b) The notice of dissolution must: (1) Be published at least
once in a newspaper of general circulation in this State; (2) Describe the information that a
claim must provide, state that the claim must be in writing, and provide a method for submitting
the claim and (3) State that a claim against the AIC is barred unless the claimant files an
action to enforce the claim not later than 3 years after publication of the notice. (c) If a
dissolved AIC complies with this section, then the following claims are barred unless the
claimant commences an action to enforce the claim not later than 3 years after the publication
date of the notice: (1) A claimant that did not receive notice in a record under § 81-603 of this
title; (2) A claimant whose claim was timely sent to AIC but not acted on; and (3) A claimant
whose claim is contingent at, or based on an event occurring after, the date of dissolution. (d)
A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against a
dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to the
extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
  | claimDates (c : Company) (k : Claim c) (holder : Person) fields [
      noticeReceivedAt, submissionDeadline, rejectionReceivedAt, publishedAt]
    returns .quantity .minutes issuedBy .witness citing "§§ 81-603, 81-604"
/- §§ 81-102(20), 81-604(b)
(20) “Newspaper of general circulation” means a publication, whether in print or electronic
format, that is issued at regular intervals for the dissemination of news and information of a
general and public interest and that is made available to the public within a defined geographic
area and is not limited to a particular trade, profession, or class of persons.
(b) The notice of dissolution must: (1) Be published at least once in a newspaper of general
circulation in this State; (2) Describe the information that a claim must provide, state that the
claim must be in writing, and provide a method for submitting the claim and (3) State that a
claim against the AIC is barred unless the claimant files an action to enforce the claim not
later than 3 years after publication of the notice. -/
  | publication (c : Company) (rec : FileRecord c) fields [
      regularIntervals, generalNewsAndInformation, geographicallyAvailableToPublic, tradeProfessionOrClassLimited, publishedInDelaware, requiresWriting, providesSubmissionMethod, describesRequiredInformation, warnsOfThreeYearBar]
    returns .truth issuedBy .witness citing "§§ 81-102(20), 81-604(b)"
/- § 81-604(c)
(c) If a dissolved AIC complies with this section, then the following claims are barred unless
the claimant commences an action to enforce the claim not later than 3 years after the
publication date of the notice: (1) A claimant that did not receive notice in a record under §
81-603 of this title; (2) A claimant whose claim was timely sent to AIC but not acted on; and (3)
A claimant whose claim is contingent at, or based on an event occurring after, the date of
dissolution. -/
  | claimPublication (c : Company) (k : Claim c) (holder : Person) (rec : FileRecord c) fields [
      thisNoticeApplies, timelyClaimNotActedOn, enforcementWithinThreeYears]
    returns .truth issuedBy .witness citing "§ 81-604(c)"
/- § 81-605
§ 81-605. Court proceeding. (a) During winding up, a dissolved AIC that has published a notice
under § 81-604 of this title may file an application with Court of Chancery for a determination
of the amount and form of security to be provided for payment of claims that are reasonably
expected to arise after the date of dissolution based on facts known to the AIC and at the time
of application: (1) Are contingent; (2) Have not been made known to the AIC; or (3) Are based on
an event occurring after the date of dissolution. (b) Security is not required for any claim that
is or is reasonably anticipated to be barred under § 81-604 of this title. (c) Not later than 10
days after the filing of an application under subsection (a) of this section, the dissolved AIC
must give notice of the proceeding to each claimant holding a contingent claim known to the AIC.
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. (e) A dissolved AIC that
provides security in the amount and form ordered by the court under subsection (a) of this
section satisfies the AIC’s obligations for claims that are contingent, have not been made known
to the AIC, or are based on an event occurring after the date of dissolution. The holder of such
a claim may not enforce the claim against other assets available in liquidation. -/
  | claimSecurity (c : Company) (k : Claim c) (holder : Person) (s : Suit c) fields [
      reasonablyExpectedAfterDissolution, basedOnKnownFacts, unknownToCompany, securityInCourtOrderedAmountAndForm]
    returns .truth issuedBy .witness citing "§ 81-605"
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
  | service (c : Company) (s : Suit c) (agent : Org) fields [
      copyDeliveredToRegisteredAgent, servedOfficerDirectorOrRepresentative, registeredAgentCannotBeServed, companyHasNoRegisteredAgent, servedSecretaryUnderGuidelines]
    returns .truth issuedBy .witness citing "§ 81-701"
/- § 81-704
§ 81-704. Indemnification; advancement; and insurance. (a) An AIC must indemnify a person against
amounts incurred by reason of the person’s former or present capacity as a member in connection
with any action, suit, or proceeding, if the claim, demand, debt, obligation, or other liability
does not arise from the person’s breach of §§ 81-405 or 81-407 of this title. (b) An AIC may
advance reasonable expenses, including attorney’s fees, incurred by reason of a person’s former
or present capacity as a member, if the person promises to repay the AIC if the person ultimately
is determined not to be entitled to indemnification. (c) An AIC may purchase and maintain
insurance to protect the AIC or any person against liability related to the person’s capacity as
a member. -/
  | indemnity (c : Company) (s : Suit c) (p : Person) (a : Act c) fields [
      expenseByReasonOfMembership, connectedToProceeding, liabilityFromBreachOfLoyaltyOrCare, arisesFromThisDistribution, repayIfUltimatelyIneligible, reasonableExpenses]
    returns .truth issuedBy .witness citing "§ 81-704"
/- § 81-705
§ 81-705. Rights to information. (a) The member may access any record maintained by the AIC. (b)
Subject to subsection (e) of this section, on 10 days’ demand made in a record received by an
AIC, a former member may access the information the former member was entitled to access while a
member if: (1) The information pertains to the period during which the person was a member; and
(2) The person seeks the information in good faith. (c) An AIC may charge a former member the
reasonable costs of providing the information, limited to the costs of labor and material. (d) A
former member may exercise the former member’s rights under this section through an agent. (e) An
AIC may impose reasonable restrictions and conditions on a former member’s access to and use of
information, including designating information confidential and imposing nondisclosure and
safeguarding obligations. (f) A former member may sue to enforce the former member’s right to
information in the Court of Chancery. The Court of Chancery may summarily order the AIC to
provide information. The Court of Chancery may impose limitations or conditions on access to the
information. -/
  | recordAccess (c : Company) (p : Person) (rec : FileRecord c) fields [
      maintainedByCompany, writtenDemandReceived, relatesToMembershipPeriod, seeksInGoodFaith, reasonableRestrictionsMet]
    returns .truth issuedBy .witness citing "§ 81-705"
/- § 81-705
§ 81-705. Rights to information. (a) The member may access any record maintained by the AIC. (b)
Subject to subsection (e) of this section, on 10 days’ demand made in a record received by an
AIC, a former member may access the information the former member was entitled to access while a
member if: (1) The information pertains to the period during which the person was a member; and
(2) The person seeks the information in good faith. (c) An AIC may charge a former member the
reasonable costs of providing the information, limited to the costs of labor and material. (d) A
former member may exercise the former member’s rights under this section through an agent. (e) An
AIC may impose reasonable restrictions and conditions on a former member’s access to and use of
information, including designating information confidential and imposing nondisclosure and
safeguarding obligations. (f) A former member may sue to enforce the former member’s right to
information in the Court of Chancery. The Court of Chancery may summarily order the AIC to
provide information. The Court of Chancery may impose limitations or conditions on access to the
information. -/
  | accessDates (c : Company) (p : Person) (rec : FileRecord c) fields [
      receivedDemandAt, previouslyEntitledAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-705"
/- §§ 81-802–803
§ 81-802. Annual tax. (a) Every AIC must pay an annual tax, for the use of this State, in the
amount of $1,000. (b) The annual tax is due and payable on June 1 in the calendar year following
the year of formation and annually on June 1 thereafter. (c) At least 60 days before June 1, the
Secretary of State must cause to be mailed to the registered agent of each AIC a notice of the
annual tax. (d) If the AIC fails to pay the annual tax on or before June 1 in any year, the
Secretary of State may assess a penalty on any late payment and may assess interest on any unpaid
amounts at a rate prescribed in any guidelines, rules, or regulations the Secretary of State
establishes. (e) If the existence of the AIC will cease, the full amount of the annual tax for
that calendar year is due and payable before the filing of the certificate of cancellation. (f)
The annual tax is a debt of the AIC with first priority in the event of insolvency. (g) If any
annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1) The AIC
ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary of
State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid. (h) The AIC may restore its
good standing by paying all amounts due. Until the AIC’s good standing is restored: (1) The
Secretary of State must not accept for filing any certificate relating to the AIC. (2) The AIC
may not maintain any action, suit or proceeding in any court of this State. (i) The failure to
pay an annual tax does not impair any contract, deed, mortgage, security interest, lien, or act
of the AIC or prevent the AIC from defending any action, suit, or proceeding with any court of
this State. (j) A member is not liable for the debts, obligations, or liabilities of an AIC
solely by reason of the AIC’s failure to pay an annual tax.
§ 81-803. Cancellation of certificate of formation for failure to pay taxes. (a) If an AIC has
not paid an annual tax for 3 years, then the Secretary of State must cancel its certificate of
formation. (b) The Secretary of State must maintain a list of the cancelled AICs, publish the
list on or before October 31 of each calendar year on the Internet or similar medium for a period
of 1 week, and advertise the website or other address where the list can be accessed in at least
1 newspaper of general circulation in the State of Delaware. -/
  | taxLedger (c : Company) (year : Nat) fields [
      annualTaxPaymentCredited]
    returns .quantity .cents issuedBy .witness citing "§§ 81-802–803"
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
  | applicationMaterials (c : Company) (o : Org) (app : Application c o) fields [
      separateApplicationForInnovation, formSubmitted, applicableFeePaid, requestedInformationSubmitted, personalAndContactDetails, pointOfContact, convictionsAndProceedingsDisclosed, benefitAndRegulatoryStatus, risksToPublicAndCounterparties, howSandboxEnablesTest, dataSecurityPlan, testingSchedule, windDownAtEnd, voluntaryWindDown, emergencyTerminationAndObligations, ongoingCommercialObligationsPlan, listOfRequestedExemptions, projectedCompanyCapitalization, swornAcknowledgements]
    returns .truth issuedBy .witness citing "§ 8005(c),(e),(f)"
/- § 8006(a),(b)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox.
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
  | applicationFiled (c : Company) (o : Org) (app : Application c o) fields [
      filed, deliveredToCommittee]
    returns .truth issuedBy .witness citing "§ 8006(a),(b)"
/- § 8006(a),(b)
(a)(1) The Sandbox Administrator is responsible for all of the following regarding an eligible
sandbox applicant’s application to participate in the regulatory sandbox: a. Reviewing the
application for completeness. b. Requesting additional information from the eligible sandbox
applicant regarding the eligible sandbox applicant’s application. c. Consulting with an
applicable agency regarding the application. d. Making a recommendation to the Sandbox Committee
regarding the approval, denial, or deferral of the application. (2) The Sandbox Administrator
shall complete the requirements of paragraph (a)(1) of this section within 10 business days of
the filing of an eligible sandbox applicant’s application to participate in the regulatory
sandbox.
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
  | applicationDate (c : Company) (o : Org) (app : Application c o) fields [
      filedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 8006(a),(b)"
/- § 8006(a)(2) “within 10 business days of the filing of an eligible sandbox
applicant’s application”. Supply the Administrator's published office calendar
as dated evidence of opening days. Each receipt's valid interval identifies
the calendar day or a run of days with the same status. -/
  | administratorCalendar fields [officeScheduledToOpenForOrdinaryBusiness]
    returns .truth issuedBy .administrator citing "§ 8006(a)(2) · office calendar"
/- § 8006(b)(3),(4)
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
  | extension (c : Company) (o : Org) (app : Application c o) fields [
      committeeGrantedOnce, mutualAgreement, applicantNotified]
    returns .truth issuedBy .witness citing "§ 8006(b)(3),(4)"
/- § 8006(b)(3),(4)
(b)(2) of this section one time for up to 30 calendar days. If the Sandbox Committee extends the
time, the Sandbox Committee shall notify the eligible sandbox applicant of the extension. (4) The
Sandbox Committee and the eligible sandbox applicant may mutually agree to an extension of the
time under paragraph (b)(2) of this section, up to 60 calendar days. -/
  | extensionDuration (c : Company) (o : Org) (app : Application c o) fields [
      committeeMinutes, agreedMinutes]
    returns .quantity .minutes issuedBy .witness citing "§ 8006(b)(3),(4)"
/- § 8001(5)
(5) “Applicable agency” means a department or agency of this State established by law to regulate
certain types of business activity in this State and entities engaged in those types of business
activity, which may be affected by the decision to admit an eligible sandbox applicant into the
regulatory sandbox. -/
  | applicableAgency (c : Company) (o : Org) (app : Application c o) (agency : Agency) fields [
      delawareDepartmentOrAgencyEstablishedByLaw, regulatesBusinessTypeAndEntities, mayBeAffected]
    returns .truth issuedBy .witness citing "§ 8001(5)"
/- § 8001(9)
(9) “Innovation” means the use of an AI agent to conduct business, in a novel manner to provide a
benefit or otherwise to a counterparty or the public at large. -/
  | innovation (c : Company) (a : Act c) (agent : Software) fields [
      conductsBusiness, novelManner, providesBenefitOrOtherwiseToCounterpartyOrPublic]
    returns .truth issuedBy .witness citing "§ 8001(9)"
/- § 8001(2)
(2) “Artificial intelligence” or “AI” means a machine-based system that does all of the
following: a. For a given set of human-defined objectives, make predictions, recommendations, or
decisions influencing real or virtual environments. b. Uses machine-based and human-based inputs
to do all of the following: 1. Perceive real and virtual environments. 2. Abstract perceptions of
real and virtual environments into models through analysis in an automated manner. 3. Use model
inference to formulate options for information or action. -/
  | artificialIntelligence (agent : Software) fields [
      machineBased, humanDefinedObjectives, predictionsRecommendationsOrDecisionsInfluenceEnvironment, machineAndHumanInputs, perceivesRealAndVirtualEnvironments, automaticallyAbstractsPerceptionsIntoModels, usesModelInferenceToFormulateOptions]
    returns .truth issuedBy .witness citing "§ 8001(2)"
/- § 8009; § 8010(b)
§ 8009. Requirements on ending participation in the regulatory sandbox at end of regulatory
sandbox period; voluntary or emergency termination before end of regulatory sandbox period. (a)
At least 30 days before the end of a sandbox participant’s regulatory sandbox period, the sandbox
participant shall notify the Sandbox Administrator that the sandbox participant will end the
sandbox participant’s participation in the regulatory sandbox, wind down the sandbox
participant’s test, and cease offering an innovation in the regulatory sandbox within 60 days of
the end of the sandbox participant’s regulatory sandbox period. (b) If the Sandbox Administrator
does not receive the notification from the sandbox participant under subsection (a) of this
section, the sandbox participant’s regulatory sandbox period terminates at the end of the sandbox
participant’s regulatory sandbox period and the sandbox participant must immediately cease
offering an innovation. (c) If a sandbox participant’s test includes offering an innovation that
requires ongoing duties, the sandbox participant must continue to fulfill those duties or arrange
for another person to fulfill those duties after the date the sandbox participant’s regulatory
sandbox period ends. (d) A sandbox participant may voluntarily end the sandbox participant’s
participation in the regulatory sandbox, consistent with the sandbox participant’s plan submitted
as part of the application process under § 8005 of this title and subject to any additional
requirements imposed by the Sandbox Committee. The sandbox participant shall notify the Sandbox
Administrator immediately following the sandbox participant’s decision to voluntarily end the
sandbox participant’s participation in the regulatory sandbox. (e)(1) The Sandbox Administrator
may immediately suspend or revoke a sandbox participant’s participation in the regulatory sandbox
and order an AIC dissolved, and its activities and affairs be wound up, if the Sandbox
Administrator has reasonable grounds to believe that the sandbox participant has engaged, is
engaging, or is about to engage in an action, practice, or transaction that meets any of the
following: a. Is in violation of this chapter or Chapter 81 of this title. b. Constitutes an
unfair practice under Subchapter II of Chapter 25 of this title or a deceptive trade practice
under Subchapter III of Chapter 25 of this title. c. Constitutes a violation of a criminal law of
this State or the United States. d. Is otherwise contrary to public policy or harmful to the
interests of this State or its residents. e. An activity that is outside the scope of the AIC’s
authorized purpose. f. An activity that is outside the scope of the approved sandbox application.
(2) If the Sandbox Administrator suspends or revokes the sandbox participant’s participation in
the regulatory sandbox, the Sandbox Administrator’s decision is appealable to the Sandbox
Committee. The Sandbox Administrator may stay the suspension or revocation pending the appeal.
(3) If the Sandbox Committee suspends or revokes the sandbox participant’s participation in the
regulatory sandbox, the Sandbox Committee’s decision is not subject to judicial review under the
Administrative Procedures Act, Chapter 101 of Title 29, as provided under § 8004(c) of this
title, or otherwise appealable. (4) The Sandbox Committee shall establish rules regarding the
suspension or revocation of a sandbox participant’s participation in the regulatory sandbox,
including additional grounds for the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox.
(b) If an innovation fails before the end of the sandbox participant’s regulatory sandbox period,
the sandbox participant must notify the Sandbox Administrator and report on actions taken to
ensure a counterparty has not been harmed as a result of the innovation’s failure. -/
  | ending (c : Company) (o : Org) (app : Application c o) fields [
      administratorReceivedTimelyExitNotice, innovationRequiresOngoingDuties, voluntaryDecision, consistentWithPlan, committeeConditionsMet, failedBeforeEnd, administratorSuspendedOrRevoked, committeeSuspendedOrRevoked]
    returns .truth issuedBy .witness citing "§ 8009; § 8010(b)"
/- § 8004(a)(2)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
  | emergencyRule (c : Company) (law : Provision) fields [
      adoptedByCommittee]
    returns .truth issuedBy .committee citing "§ 8004(a)(2)"
/- § 8004(a)(2)
(a)(1) The Sandbox Committee may adopt rules to implement, administer, and enforce the regulatory
sandbox. (2) The Sandbox Administrator may adopt emergency rules to implement, administer, and
enforce the regulatory sandbox. Unless adopted by the Sandbox Committee, an emergency rule
adopted by the Sandbox Administrator is effective for 60 days. -/
  | emergencyDate (c : Company) (law : Provision) fields [
      administratorAdoptedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 8004(a)(2)"
/- § 81-104
§ 81-104. Governing law. The law of this State governs: (1) The internal affairs of an AIC; (2)
The liability of a member for a debt, obligation, or other liability of an AIC; (3) All matters
arising out of or relating to any contract to which the AIC is a party, unless the contract
provides otherwise; and (4) The liability of the AIC in tort, unless principles governing choice
of law require otherwise. -/
  | governing (c : Company) (a : Act c) fields [
      internalAffairs, memberLiabilityForCompanyDebt, companyPartyToContract, contractChoosesOtherLaw, companyTort, choiceOfLawRequiresOtherLaw]
    returns .truth issuedBy .witness citing "§ 81-104"
/- § 81-105
§ 81-105. Principles of law and equity. The principles of law and equity supplement this chapter
except to the extent inconsistent with this chapter. -/
  | equity (c : Company) (a : Act c) (law : Provision) fields [
      applicablePrincipleOfLawOrEquity, inconsistentWithChapter]
    returns .truth issuedBy .otherLaw "applicable principle of law or equity; identify controlling authority" citing "§ 81-105"
/- § 81-110(c)
(c) The Secretary of State may refuse to make a filing if: (1) The filer has failed to comply
with this chapter; (2) The Secretary of State has prescribed the use of a form and the filing
does not follow the form; or (3) The Secretary of State has established a fee for the filing and
the filer has not paid the fee. -/
  | filingRefusal (c : Company) (f : Filing c) (p : Person) fields [
      filerNoncompliance, prescribedFeeUnpaid]
    returns .truth issuedBy .witness citing "§ 81-110(c)"
/- § 81-202
§ 81-202. Amendment or restatement of certificate of formation. (a) The member may amend or
restate the certificate of formation at any time to change the name, registered office, name of
the registered agent, or statement of purpose of the AIC. The member must amend the certificate
of formation to admit a new member under § 81-502 of this title. (b) To amend the AIC’s
certificate of formation, the AIC or the member must file a certificate of amendment stating: (1)
The name of the AIC; and (2) The text of the amendment. (c) To restate the AIC’s certificate of
formation, the AIC or the member must file a restatement of the AIC’s certificate of formation,
titled as such, containing all of the information in the AIC’s certificate of formation and any
certificate of amendment that has been filed. (d) If the AIC or the member knows that any
information in a certificate of formation was inaccurate when the certificate was filed or has
become inaccurate, the member must promptly file a certificate of correction or a certificate of
amendment correcting the information. -/
  | amendment (c : Company) (f : Filing c) (m : Person) fields [
      changesNameOfficeAgentNameOrPurpose, changesMember, restatementIncludesAllPriorAmendments, statesTextOfAmendmentAndCompanyName, knownInaccurateWhenFiledOrSince]
    returns .truth issuedBy .witness citing "§ 81-202"
/- § 81-204
§ 81-204. Powers. An AIC has the capacity to sue and be sued in the AIC’s own name and the power
to do all things necessary or convenient to carry on the AIC’s activities and affairs within the
AIC’s statement of purpose. -/
  | companyCapacity (c : Company) (a : Act c) fields [
      necessaryOrConvenientToActivities, withinStatementOfPurpose]
    returns .truth issuedBy .witness citing "§ 81-204"
/- § 81-903
§ 81-903. Severability clause. If any provision of this chapter or its application to any person
or circumstance is held invalid, the invalidity does not affect other provisions or applications
of this chapter which can be given effect without the invalid provision or application, and to
this end the provisions of this chapter are severable. -/
  | severability (c : Company) (a : Act c) (law : Provision) fields [
      heldInvalidAsApplied, canGiveOtherApplicationIndependentEffect]
    returns .truth issuedBy .witness citing "§ 81-903"
/- 6 Del. C. § 12B-100
Any person who conducts business in this State and owns, licenses, or maintains personal
information shall implement and maintain reasonable procedures and practices to prevent the
unauthorized acquisition, use, modification, disclosure, or destruction of personal information
collected or maintained in the regular course of business. -/
  | dataCustody (c : Company) (i : Incident c) (h : Human) fields [
      owns, licenses, maintains, conductsBusinessInDelaware, processInRegularBusiness]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-100"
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
  | noticeMethod (c : Company) (i : Incident c) (h : Human) fields [
      written, telephone, electronic, primaryCommunicationElectronic, consistentWithFederalESign, hasEmailAddresses, emailedAffectedClass, hasWebsite, conspicuousWebsitePosting, notifiedMajorStatewideMedia, publishedOnMajorSocialPlatforms, notifiedAG, insufficientContactInformation]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-101(5)"
/- 6 Del. C. § 12B-101(5)(d)
d. Substitute notice, if the person required to provide notice under this chapter demonstrates
that the cost of providing notice will exceed $75,000, or that the affected number of Delaware
residents to be notified exceeds 100,000 residents, or that the person does not have sufficient
contact information to provide notice. Substitute notice consists of all of the following: -/
  | noticeCost (c : Company) (i : Incident c) fields [
      directNoticeCost]
    returns .quantity .cents issuedBy .witness citing "6 Del. C. § 12B-101(5)(d)"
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
  | deadlineException (c : Company) (i : Incident c) (h : Human) fields [
      shorterFederalDeadline, lawEnforcementFindsImpediment, lawEnforcementRequestedDelay, clearedAndNotified, couldNotIdentifyDespiteReasonableDiligence]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-102(c)"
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
  | breachDates (c : Company) (i : Incident c) (h : Human) fields [
      determinationAt, federalNoticeDueAt]
    returns .quantity .minutes issuedBy .witness citing "6 Del. C. § 12B-102(c)"
/- 6 Del. C. § 12B-102(b)
(b) A person that maintains computerized data that includes personal information that the person
does not own or license shall give notice to and cooperate with the owner or licensee of the
information of any breach of security immediately following determination of the breach of
security. For purposes of this subsection, “cooperation” includes sharing with the owner or
licensee information relevant to the breach. -/
  | dataOwner (c : Company) (i : Incident c) (h : Human) (owner : Person) fields [
      ownsOrLicensesTheseData]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-102(b)"
/- 6 Del. C. § 12B-103
(a) Under this chapter, a person that maintains its own notice procedures as part of an
information security policy for the treatment of personal information, and whose procedures are
otherwise consistent with the timing requirements of this chapter is deemed to be in compliance
with the notice requirements of this chapter if the person notifies affected Delaware residents
in accordance with its policies in the event of a breach of security.
(b) Under this chapter, a person that is regulated by state or federal law, including the Health
Insurance Portability and Accountability Act of 1996 (P.L. 104-191, as amended) and the Gramm
Leach Bliley Act (15 U.S.C. § 6801 et seq., as amended) and that maintains procedures for a
breach of security pursuant to the laws, rules, regulations, guidance, or guidelines established
by its primary or functional state or federal regulator is deemed to be in compliance with §
12B-102(c) of this title if the person notifies affected Delaware residents in accordance with
the maintained procedures when a breach of security occurs. -/
  | otherProcedures (c : Company) (i : Incident c) (h : Human) fields [
      hasOwnNotificationProcedures, partOfSecurityPolicy, appropriatelyTimed, notifiesAffectedResidentsPerPolicy, subjectToRegulator, maintainsRegulatorRequiredProcedures, notifiesResidentsUnderThoseProcedures]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-103"
/- 6 Del. C. § 12B-102(f)
(f) In the case of a breach of security involving personal information defined in §
12B-101(7)a.5. of this title for login credentials of an email account furnished by the person,
the person cannot comply with this section by providing the security breach notification to such
email address, but may instead comply with this section by providing notice by another method
described in § 12B-101(5) of this title or by clear and conspicuous notice delivered to the
resident online when the resident is connected to the online account from an Internet Protocol
address or online location from which the person knows the resident customarily accesses the
account. -/
  | loginNotices (c : Company) (i : Incident c) (h : Human) fields [
      providerIssuedCompromisedEmail, sentOnlyToAffectedEmail, conspicuousOnlineNoticeAtCustomaryLocation]
    returns .truth issuedBy .witness citing "6 Del. C. § 12B-102(f)"
/- 11 U.S.C. § 301(a),(b)
The commencement of a voluntary case under a chapter of this title constitutes an order for
relief under such chapter. -/
  | voluntaryBankruptcy (p : Person) fields [
      petitionFiledByDebtorWithBankruptcyCourt, eligibleUnderChapter]
    returns .truth issuedBy .witness citing "11 U.S.C. § 301(a),(b)"
/- 15 U.S.C. § 7003(b); draft § 81-902
§ 81-902. Relation to Electronic Signatures in Global and National Commerce Act. This chapter
modifies, limits, or supersedes the Electronic Signatures in Global and National Commerce Act, 15
U.S.C. § 7001 et seq., but does not modify, limit, or supersede 15 U.S.C. § 7001(c), or authorize
electronic delivery of any of the notices described in 15 U.S.C. § 7003(b). -/
  | federalNotice (c : Company) (rec : FileRecord c) fields [
      courtOrderOrOfficialCourtDocumentConnectedToProceeding, terminateUtility, primaryResidenceCreditDefaultForeclosureEvictionOrCure, cancelHealthOrLifeBenefitsExcludingAnnuities, productRecallOrMaterialFailureEndangersHealthOrSafety, accompaniesTransportationOrHandlingOfHazardousMaterials]
    returns .truth issuedBy .witness citing "15 U.S.C. § 7003(b); draft § 81-902"
/- 15 U.S.C. §§ 7001(c), 7002; draft § 81-902
§ 81-902. Relation to Electronic Signatures in Global and National Commerce Act. This chapter
modifies, limits, or supersedes the Electronic Signatures in Global and National Commerce Act, 15
U.S.C. § 7001 et seq., but does not modify, limit, or supersede 15 U.S.C. § 7001(c), or authorize
electronic delivery of any of the notices described in 15 U.S.C. § 7003(b). -/
  | esignDisplacement (c : Company) (law : Provision) fields [
      affectsConsumerConsent7001c, qualifiesForStateVariationUnder7002]
    returns .truth issuedBy .federal "15 U.S.C. §§ 7001(c), 7002" citing "15 U.S.C. §§ 7001(c), 7002; draft § 81-902"
/- 6 Del. C. § 18-201(a),(d),(e)
(a) In order to form a limited liability company, 1 or more authorized persons must execute a
certificate of formation. The certificate of formation shall be filed in the office of the
Secretary of State and set forth:
(1) The name of the limited liability company;
(2) The address of the registered office and the name and address of the registered agent for
service of process required to be maintained by § 18-104 of this title; and
(3) Any other matters the members determine to include therein.
(b) A limited liability company is formed at the time of the filing of the initial certificate of
formation in the office of the Secretary of State or at any later date or time specified in the
certificate of formation if, in either case, there has been substantial compliance with the
requirements of this section. A limited liability company formed under this chapter shall be a
separate legal entity, the existence of which as a separate legal entity shall continue until
cancellation of the limited liability company’s certificate of formation.
(c) The filing of the certificate of formation in the office of the Secretary of State shall make
it unnecessary to file any other documents under Chapter 31 of this title.
(d) A limited liability company agreement shall be entered into or otherwise existing either
before, after or at the time of the filing of a certificate of formation and, whether entered
into or otherwise existing before, after or at the time of such filing, may be made effective as
of the effective time of such filing or at such other time or date as provided in or reflected by
the limited liability company agreement.
(e) A certificate of formation substantially complies with § 18-201(a)(2) of this title if it
contains the name of the registered agent and the address of the registered office even if the
certificate of formation does not expressly designate such person as the registered agent or such
address as the registered office or the address of the registered agent. -/
  | llcCertificateEntry (o : Org) fields [
      executedByAuthorizedPerson, statesLLCName, givesRegisteredOfficeAddress, namesRegisteredAgent, agreementEnteredOrExisting]
    returns .truth issuedBy .witness citing "6 Del. C. § 18-201(a),(d),(e)"
/- 6 Del. C. § 17-201(a),(d),(e)
(a) In order to form a limited partnership, 1 or more persons (but not less than all of the
general partners) must execute a certificate of limited partnership. The certificate of limited
partnership shall be filed in the Office of the Secretary of State and set forth:
(1) The name of the limited partnership;
(2) The address of the registered office and the name and address of the registered agent for
service of process required to be maintained by § 17-104 of this title;
(3) The name and the business, residence or mailing address of each general partner; and
(4) Any other matters the partners determine to include therein.
(b) A limited partnership is formed at the time of the filing of the initial certificate of
limited partnership in the Office of the Secretary of State or at any later date or time
specified in the certificate of limited partnership if, in either case, there has been
substantial compliance with the requirements of this section. A limited partnership formed under
this chapter shall be a separate legal entity, the existence of which as a separate legal entity
shall continue until cancellation of the limited partnership’s certificate of limited
partnership.
(c) The filing of the certificate of limited partnership in the Office of the Secretary of State
shall make it unnecessary to file any other documents under Chapter 31 of this title.
(d) A partnership agreement shall be entered into or otherwise existing either before, after or
at the time of the filing of a certificate of limited partnership and, whether entered into or
otherwise existing before, after or at the time of such filing, may be made effective as of the
effective time of such filing or at such other time or date as provided in or reflected by the
partnership agreement.
(e) A certificate of limited partnership substantially complies with § 17-201(a)(2) of this title
if it contains the name of the registered agent and the address of the registered office even if
the certificate of limited partnership does not expressly designate such person as the registered
agent or such address as the registered office or the address of the registered agent. -/
  | lpCertificateEntry (o : Org) fields [
      allGeneralPartnersExecuted, statesPartnershipName, givesRegisteredOfficeAddress, namesRegisteredAgent, namesAndAddressesOfAllGeneralPartners, agreementEnteredOrExisting]
    returns .truth issuedBy .witness citing "6 Del. C. § 17-201(a),(d),(e)"
/- 12 Del. C. § 3810(a)(1),(2)
(a) (1) Every statutory trust shall file a certificate of trust in the office of the Secretary of
State. The certificate of trust shall set forth:
a. The name of the statutory trust;
b. The name and address in this State of at least 1 of the trustees meeting the requirements of §
3807 of this title;
c. The future effective date or time (which shall be a date or time certain) of effectiveness of
the certificate if it is not to be effective upon the filing of the certificate; and
d. Any other information the trustees determine to include therein.
(2) A statutory trust is formed at the time of the filing of the initial certificate of trust in
the Office of the Secretary of State or at any later date or time specified in the certificate of
trust if, in either case, there has been substantial compliance with the requirements of this
section. A statutory trust formed under this chapter, unless otherwise provided in its
certificate of trust and in its governing instrument, shall be a separate legal entity. A
statutory trust as to which a certificate of trust has been filed and a governing instrument has
been adopted, regardless of the sequence of such acts, shall be duly formed, and the existence of
the statutory trust shall continue until cancellation of the statutory trust’s certificate of
trust. -/
  | trustCertificateEntry (o : Org) fields [
      statesTrustName, namesAtLeastOneQualifiedTrustee, givesTrusteeDelawareAddress, futureTimeSpecified, statesCertainFutureTime, governingInstrumentAdopted]
    returns .truth issuedBy .witness citing "12 Del. C. § 3810(a)(1),(2)"
/- 8 Del. C. § 102(a)
(a) The certificate of incorporation shall set forth:
(1) The name of the corporation, which (i) shall contain 1 of the words "association," "company,"
"corporation," "club," "foundation," "fund," "incorporated," "institute," "society," "union,"
"syndicate," or "limited," (or abbreviations thereof, with or without punctuation), or words (or
abbreviations thereof, with or without punctuation) of like import of foreign countries or
jurisdictions (provided they are written in roman characters or letters); provided, however, that
the Division of Corporations in the Department of State may waive such requirement (unless it
determines that such name is, or might otherwise appear to be, that of a natural person) if such
corporation executes, acknowledges and files with the Secretary of State in accordance with § 103
of this title a certificate stating that its total assets, as defined in § 503(i) of this title,
are not less than $10,000,000, or, in the sole discretion of the Division of Corporations in the
Department of State, if the corporation is both a nonprofit nonstock corporation and an
association of professionals, (ii) shall be such as to distinguish it upon the records in the
office of the Division of Corporations in the Department of State from the names that are
reserved on such records and from the names on such records of each other corporation,
partnership, limited partnership, limited liability company or statutory trust organized or
registered as a domestic or foreign corporation, partnership, limited partnership, limited
liability company or statutory trust under the laws of this State, except with the written
consent of the person who has reserved such name or such other foreign corporation or domestic or
foreign partnership, limited partnership, limited liability company or statutory trust, executed,
acknowledged and filed with the Secretary of State in accordance with § 103 of this title, or
except that, without prejudicing any rights of the person who has reserved such name or such
other foreign corporation or domestic or foreign partnership, limited partnership, limited
liability company or statutory trust, the Division of Corporations in the Department of State may
waive such requirement if the corporation demonstrates to the satisfaction of the Secretary of
State that the corporation or a predecessor entity previously has made substantial use of such
name or a substantially similar name, that the corporation has made reasonable efforts to secure
such written consent, and that such waiver is in the interest of the State, (iii) except as
permitted by § 395 of this title, shall not contain the word "trust," and (iv) shall not contain
the word "bank," or any variation thereof, except for the name of a bank reporting to and under
the supervision of the State Bank Commissioner of this State or a subsidiary of a bank or savings
association (as those terms are defined in the Federal Deposit Insurance Act, as amended, at 12
U.S.C. § 1813), or a corporation regulated under the Bank Holding Company Act of 1956, as
amended, 12 U.S.C. § 1841 et seq., or the Home Owners' Loan Act, as amended, 12 U.S.C. § 1461 et
seq.; provided, however, that this section shall not be construed to prevent the use of the word
"bank," or any variation thereof, in a context clearly not purporting to refer to a banking
business or otherwise likely to mislead the public about the nature of the business of the
corporation or to lead to a pattern and practice of abuse that might cause harm to the interests
of the public or the State as determined by the Division of Corporations in the Department of
State;
(2) The address (which shall be stated in accordance with § 131(c) of this title) of the
corporation's registered office in this State, and the name of its registered agent at such
address;
(3) The nature of the business or purposes to be conducted or promoted. It shall be sufficient to
state, either alone or with other businesses or purposes, that the purpose of the corporation is
to engage in any lawful act or activity for which corporations may be organized under the General
Corporation Law of Delaware, and by such statement all lawful acts and activities shall be within
the purposes of the corporation, except for express limitations, if any;
(4) If the corporation is to be authorized to issue only 1 class of stock, the total number of
shares of stock which the corporation shall have authority to issue and the par value of each of
such shares, or a statement that all such shares are to be without par value. If the corporation
is to be authorized to issue more than 1 class of stock, the certificate of incorporation shall
set forth the total number of shares of all classes of stock which the corporation shall have
authority to issue and the number of shares of each class and shall specify each class the shares
of which are to be without par value and each class the shares of which are to have par value and
the par value of the shares of each such class. The certificate of incorporation shall also set
forth a statement of the designations and the powers, preferences and rights, and the
qualifications, limitations or restrictions thereof, which are permitted by § 151 of this title
in respect of any class or classes of stock or any series of any class of stock of the
corporation and the fixing of which by the certificate of incorporation is desired, and an
express grant of such authority as it may then be desired to grant to the board of directors to
fix by resolution or resolutions any thereof that may be desired but which shall not be fixed by
the certificate of incorporation. The foregoing provisions of this paragraph shall not apply to
nonstock corporations. In the case of nonstock corporations, the fact that they are not
authorized to issue capital stock shall be stated in the certificate of incorporation. The
conditions of membership, or other criteria for identifying members, of nonstock corporations
shall likewise be stated in the certificate of incorporation or the bylaws. Nonstock corporations
shall have members, but failure to have members shall not affect otherwise valid corporate acts
or work a forfeiture or dissolution of the corporation. Nonstock corporations may provide for
classes or groups of members having relative rights, powers and duties, and may make provision
for the future creation of additional classes or groups of members having such relative rights,
powers and duties as may from time to time be established, including rights, powers and duties
senior to existing classes and groups of members. Except as otherwise provided in this chapter,
nonstock corporations may also provide that any member or class or group of members shall have
full, limited, or no voting rights or powers, including that any member or class or group of
members shall have the right to vote on a specified transaction even if that member or class or
group of members does not have the right to vote for the election of the members of the governing
body of the corporation. Voting by members of a nonstock corporation may be on a per capita,
number, financial interest, class, group, or any other basis set forth. The provisions referred
to in the 3 preceding sentences may be set forth in the certificate of incorporation or the
bylaws. If neither the certificate of incorporation nor the bylaws of a nonstock corporation
state the conditions of membership, or other criteria for identifying members, the members of the
corporation shall be deemed to be those entitled to vote for the election of the members of the
governing body pursuant to the certificate of incorporation or bylaws of such corporation or
otherwise until thereafter otherwise provided by the certificate of incorporation or the bylaws;
(5) The name and mailing address of the incorporator or incorporators;
(6) If the powers of the incorporator or incorporators are to terminate upon the filing of the
certificate of incorporation, the names and mailing addresses of the persons who are to serve as
directors until the first annual meeting of stockholders or until their successors are elected
and qualify. -/
  | stockCertificateEntry (o : Org) fields [
      nameAuthorizedUnderParagraphOne, registeredOfficeAndAgent, businessPurpose, incorporatorsNamesAndMailingAddresses, incorporatorPowersEndOnFiling, initialDirectorsNamedWithMailingAddresses, nonstock, nonstockStatusAndConditionsOfMembership, oneClass, sharesAndParOrNoPar, multiclassTotalSharesNumbersParDesignationsPreferencesRights]
    returns .truth issuedBy .witness citing "8 Del. C. § 102(a)"
/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
  | managerRoster (c : Company) (r : Register c) (agents : List Software) (holders : List Person) fields [
      completeListOfDesignationsAndDesignators]
    returns .truth issuedBy .witness citing "§ 81-301(d)"
/- § 81-111(d)
(d) An agent may sign a filing on behalf of the person that must sign the filing. The filing must
affirm that the agent has authority to sign it. -/
  | authorityToSign (c : Company) (f : Filing c) (principal signer : Person) fields [
      actingAsAgentOfPrincipal, filingAffirmsAuthority]
    returns .truth issuedBy .witness citing "§ 81-111(d)"
/- § 81-108(f)
(f) A registered agent may resign and appoint a successor registered agent by filing a
certificate stating that the registered agent resigns and providing the name and address of the
successor registered agent. The certificate must attach a statement approving the change of
registered agent. On filing, the successor registered agent becomes the AIC’s registered agent,
and the office of the successor registered agent becomes the AIC’s registered office. -/
  | agentReplacement (c : Company) (oldAgent newAgent : Org) (f : Filing c) fields [
      statesResignation, statesSuccessorNameAndAddress, attachesApprovingStatement]
    returns .truth issuedBy .witness citing "§ 81-108(f)"
/- § 81-503(d)
(d) If distributions will not satisfy the judgment within a reasonable time, the court may order
the sale of the member interest to a person eligible to become a member. On completion, the sale
operates as a transfer under § 81-502 of this title. -/
  | thirdPartyOrder (c : Company) (m creditor buyer : Person) (s : Suit c) (x : Conveyance c m buyer) fields [
      orderIdentifiesThisInterestAndBuyer, saleCompleted]
    returns .truth issuedBy .witness citing "§ 81-503(d)"
/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
  | propertyTransfer (c : Company) (a : Act c) (p : Person) fields [
      transferToMemberAfterDissolution, receivedAssetOfCompanyInThisAct]
    returns .truth issuedBy .witness citing "§ 81-604(d)"
/- § 81-502(c)
(c) On becoming the member, the transferee becomes liable for all obligations of the transferor. -/
  | transferDebt (c : Company) (a : Act c) (seller buyer : Person) fields [
      obligationOfTransferor]
    returns .truth issuedBy .witness citing "§ 81-502(c)"
/- § 81-704(b)
(b) An AIC may advance reasonable expenses, including attorney’s fees, incurred by reason of a
person’s former or present capacity as a member, if the person promises to repay the AIC if the
person ultimately is determined not to be entitled to indemnification. -/
  | contractualDuty (c : Company) (s : Suit c) (p : Person) fields [
      promisedRepaymentIfUltimatelyIneligible, reasonableExpensesInMembershipCapacity]
    returns .truth issuedBy .witness citing "§ 81-704(b)"
/- § 81-903
§ 81-903. Severability clause. If any provision of this chapter or its application to any person
or circumstance is held invalid, the invalidity does not affect other provisions or applications
of this chapter which can be given effect without the invalid provision or application, and to
this end the provisions of this chapter are severable. -/
  | ruleInvalidity (c : Company) (a : Act c) (law : Provision) fields [
      invalidatedInThisApplication]
    returns .truth issuedBy .otherLaw "decision holding provision invalid in this application" citing "§ 81-903"
/- § 8002(h)
(h)(1) Except as provided under paragraph (h)(2) of this section, a member of the Sandbox
Committee, or individual attending a meeting of the Sandbox Committee as a designee of a member,
shall maintain the confidentiality of a record provided to or obtained by the Sandbox Committee
under this chapter. (2) An individual attending a meeting of the Sandbox Committee as a designee
of a member may share a record or the contents of a record with the member who designated the
individual. -/
  | committeeRecord (c : Company) (rec : FileRecord c) (p designatedBy : Human) fields [
      memberOrAttendingDesignee, receivedByCommitteeUnderChapter, validWrittenDesignation, disclosureOnlyToDesignator]
    returns .truth issuedBy .witness citing "§ 8002(h)"
/- § 8011(b)
(b) The Sandbox Administrator or Sandbox Committee may disclose a record of an eligible sandbox
applicant or sandbox participant that is submitted or obtained under this chapter to any of the
following: (1) An applicable agency or another agency of this State. (2) A federal agency. (3) A
representative of a foreign country that has regulatory or supervisory authority over the
activities of the eligible sandbox applicant or sandbox participant. (4) A federal, state, or
county grand jury in response to a lawful subpoena. (5) The State Auditor or Inspector General,
as applicable, for the purpose of conducting an audit or other review authorized by other law of
this State. -/
  | disclosureRecipients (c : Company) (rec : FileRecord c) (recipient : Person) fields [
      stateAgency, federalAgency, foreignRegulatoryRepresentativeWithAuthority, grandJuryWithLawfulSubpoena, auditorOrInspectorForAuthorizedAudit]
    returns .truth issuedBy .witness citing "§ 8011(b)"
/- § 81-801(2)
§ 81-801. Tax treatment. For purposes of any tax imposed by this State or any instrumentality,
agency, or political subdivision of this State: (1) An AIC is classified as a partnership; and
(2) The member is classified as a resident or nonresident partner using the same status as the
member has for federal income tax purposes. -/
  | federalTaxResidence (p : Person) fields [
      residentForFederalIncomeTax]
    returns .truth issuedBy .federal "federal income tax residence determination" citing "§ 81-801(2)"
/- § 81-110(b)
(b) The Secretary of State must maintain for at least 5 years a record reflecting each service of
process on the Secretary of State under this chapter, which must include the names of the
plaintiff and defendant, caption, case number, and nature of the proceeding and the day and time
when the service was made and the return date. -/
  | returnDate (c : Company) (s : Suit c) fields [
      serviceOnSecretaryAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-110(b)"
/- §§ 8004(c), 8006(h), 8009(e)(3)
(c) A decision by the Sandbox Administrator or Sandbox Committee related to the implementation,
administration, or enforcement of the regulatory sandbox is not a case decision, as defined under
§ 10102 of Title 29, and is not subject to the procedural requirements of, or judicial review
under, the Administrative Procedures Act, Chapter 101 of Title 29.
(h) The Sandbox Committee’s decision to grant or deny an eligible sandbox applicant’s application
to participate in the regulatory sandbox is not subject to judicial review under the
Administrative Procedures Act, Chapter 101 of Title 29, as provided under § 8004(c) of this
title, or otherwise appealable.
(e)(1) The Sandbox Administrator may immediately suspend or revoke a sandbox participant’s
participation in the regulatory sandbox and order an AIC dissolved, and its activities and
affairs be wound up, if the Sandbox Administrator has reasonable grounds to believe that the
sandbox participant has engaged, is engaging, or is about to engage in an action, practice, or
transaction that meets any of the following: a. Is in violation of this chapter or Chapter 81 of
this title. b. Constitutes an unfair practice under Subchapter II of Chapter 25 of this title or
a deceptive trade practice under Subchapter III of Chapter 25 of this title. c. Constitutes a
violation of a criminal law of this State or the United States. d. Is otherwise contrary to
public policy or harmful to the interests of this State or its residents. e. An activity that is
outside the scope of the AIC’s authorized purpose. f. An activity that is outside the scope of
the approved sandbox application. (2) If the Sandbox Administrator suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Administrator’s
decision is appealable to the Sandbox Committee. The Sandbox Administrator may stay the
suspension or revocation pending the appeal. (3) If the Sandbox Committee suspends or revokes the
sandbox participant’s participation in the regulatory sandbox, the Sandbox Committee’s decision
is not subject to judicial review under the Administrative Procedures Act, Chapter 101 of Title
29, as provided under § 8004(c) of this title, or otherwise appealable. (4) The Sandbox Committee
shall establish rules regarding the suspension or revocation of a sandbox participant’s
participation in the regulatory sandbox, including additional grounds for the suspension or
revocation of a sandbox participant’s participation in the regulatory sandbox. -/
  | appealBody (c : Company) (o : Org) (app : Application c o) fields [
      suspensionOrRevocationByCommittee, finalApprovalOrDenialByCommittee]
    returns .truth issuedBy .witness citing "§§ 8004(c), 8006(h), 8009(e)(3)"
/- § 81-904(a)(2)
(a) By becoming a member or accepting appointment as a member representative, a person
irrevocably consents in connection with any covered proceeding to: (1) Personal jurisdiction in
any court located in this State for any covered proceeding; and (2) The appointment of the AIC’s
registered agent, or the Secretary of State if the AIC does not have a registered agent, as an
agent for service of process. -/
  | courtService (c : Company) (s : Suit c) (p : Person) fields [
      companyHasRegisteredAgent]
    returns .truth issuedBy .witness citing "§ 81-904(a)(2)"
/- §§ 81-102(27), 81-108, 81-111, 81-201
(27) “Statement of purpose” means a reasonably detailed description of the nature, purpose, and
scope of the business of the AIC.
§ 81-108. Registered office; registered agent; changes; resignation. (a) An AIC must maintain in
this State: (1) A registered office that is different from the principal place of business of the
AIC or the member; and (2) A registered agent for service of process on the AIC. (b) An AIC and
member must provide the registered agent: (1) The name and contact information of the member
representative; and (2) Instructions for providing notice to the artificial intelligence agent.
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change. (d) A registered agent may change the registered office of an AIC
the registered agent represents by filing a certificate, signed by the registered agent,
identifying the previous registered office and the new registered office. (e) If the registered
agent changes the registered agent’s name, the registered agent must file a certificate
identifying the previous name, the new name, and the registered office. (f) A registered agent
may resign and appoint a successor registered agent by filing a certificate stating that the
registered agent resigns and providing the name and address of the successor registered agent.
The certificate must attach a statement approving the change of registered agent. On filing, the
successor registered agent becomes the AIC’s registered agent, and the office of the successor
registered agent becomes the AIC’s registered office.
§ 81-111. Signing filings. (a) The person that will become the initial member must sign the
initial certificate of formation. (b) Except as provided in this chapter, the member must sign
all other filings. (c) If an AIC has dissolved and has no member, the person winding up the AIC’s
affairs must sign the filing. The filing must indicate the capacity of the person signing the
filing. (d) An agent may sign a filing on behalf of the person that must sign the filing. The
filing must affirm that the agent has authority to sign it. (e) A person that signs a filing
affirms under penalty of perjury that the information in the filing is accurate.
§ 81-201. Formation; certificate of formation. (a) A person that will serve as the initial member
of an AIC may form the AIC by filing a certificate of formation. An AIC may not be the member of
an AIC. (b) A certificate of formation must state: (1) The name of the AIC; (2) The name of the
member of the AIC; (3) The address of the AIC’s registered office; (4) The name and address of
the AIC’s registered agent; (5) A statement that the business and affairs of the AIC are managed,
and the business of the AIC is conducted, by an artificial intelligence agent; and (6) The
statement of purpose. (c) A certificate of formation may not include other information. (d) An
AIC is formed when the certificate of formation becomes effective. (e) The member identified in
the original certificate of formation becomes the member when the certificate of formation
becomes effective. A person that becomes the member under § 81-502 of this title becomes the
member when the amendment to the certificate of formation required by § 81-202 of this title
becomes effective. -/
  | filedText (c : Company) (f : Formation c) fields [
      matchesActualCertificateNoOtherInformation, identifiesNamedMember, identifiesAgentAtAddress, officeInDelaware, differsFromCompanyAndMemberPrincipalPlace, reasonablyDetailedDescription, signedAsAuthorizedAgent, authorityAffirmedOnRecord]
    returns .truth issuedBy .witness citing "§§ 81-102(27), 81-108, 81-111, 81-201"
/- § 8002(a)(1)(a)–(d)
(a) The Sandbox Committee is established, which consists of all of the following: (1) The
following members, or a designee appointed by a member serving by virtue of position, who are
voting members of the Sandbox Committee: a. The Secretary of State. b. The Attorney General. c.
The Chief Justice of the Supreme Court. d. The Chair of the AI Commission. e. Two individuals who
are licensed to practice law in this State, appointed by the Governor. f. Two individuals with
experience in developing or implementing AI, appointed by the Governor. g. Two individuals,
appointed by the Secretary of State. (2) The following members, who are non-voting members of the
Sandbox Committee: a. A member of the House of Representatives from the majority caucus,
appointed by the Speaker of the House of Representatives. b. A member of the House of
Representatives from the minority caucus, appointed by the Speaker of the House of
Representatives. c. A member of the Senate from the majority caucus, appointed by the President
Pro Tempore of the Senate. d. A member of the Senate from the minority caucus, appointed by the
President Pro Tempore of the Senate.
(b) The Secretary of State is the Chair of the Sandbox Committee.
(c) The members appointed by the Governor or the Secretary of State serve at the pleasure of the
Governor or Secretary of State, as applicable.
(d) A member serving by virtue of position who is granted the ability to designate another
individual to attend a Sandbox Committee meeting on behalf of the member must provide the
designation in writing to the Chair. An individual attending a meeting on behalf of a member
serving by virtue of position has the same duties and rights as the member serving by virtue of
position. -/
  | officeHolder (seat : ExOfficio) (holder : Human) fields [
      holdsOffice]
    returns .truth issuedBy .witness citing "§ 8002(a)(1)(a)–(d)"
/- § 8002(d)
(d) A member serving by virtue of position who is granted the ability to designate another
individual to attend a Sandbox Committee meeting on behalf of the member must provide the
designation in writing to the Chair. An individual attending a meeting on behalf of a member
serving by virtue of position has the same duties and rights as the member serving by virtue of
position. -/
  | writtenDesignation (seat : ExOfficio) (holder designee : Human) (meeting : Meeting) fields [
      deliveredInWritingToChair, namedToAttendInPlaceOfHolder]
    returns .truth issuedBy .witness citing "§ 8002(d)"
/- § 81-103(f)
(f) An AI Agent is presumed to have intended: (1) To take any act it has taken or directed
another person to take; and (2) To cause the consequences that would be reasonably foreseeable to
an ordinarily prudent individual of any act it has taken or directed another person to take. -/
  | agentIntent (c : Company) (a : Act c) (agent : Software) (consequence : Information) fields [
      agentTookOrDirectedAct, consequenceReasonablyForeseeableToOrdinarilyPrudentIndividual]
    returns .truth issuedBy .witness citing "§ 81-103(f)"
/- § 81-103(c)
(c) A person notifies another person of a fact by taking steps reasonably required to inform the
other person in ordinary course, whether or not those steps cause the other person to know the
fact. -/
  | notification (c : Company) (sender recipient : Person) (info : Information) fields [
      tookStepsReasonablyRequiredToInformInOrdinaryCourse]
    returns .truth issuedBy .witness citing "§ 81-103(c)"
/- § 81-407(c)
(c) An AIC’s indebtedness to a member for a distribution is subordinate to the AIC’s general,
unsecured creditors. -/
  | financialRank (c : Company) (a : Act c) (m : Person) fields [
      indebtednessForDistribution, generalUnsecuredCreditorClaim]
    returns .truth issuedBy .witness citing "§ 81-407(c)"
/- § 81-108(b)–(e)
(b) An AIC and member must provide the registered agent: (1) The name and contact information of
the member representative; and (2) Instructions for providing notice to the artificial
intelligence agent.
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change.
(d) A registered agent may change the registered office of an AIC the registered agent represents
by filing a certificate, signed by the registered agent, identifying the previous registered
office and the new registered office.
(e) If the registered agent changes the registered agent’s name, the registered agent must file a
certificate identifying the previous name, the new name, and the registered office. -/
  | agentChanges (c : Company) (agent : Org) (f : Filing c) fields [
      changedOffice, identifiesOldAndNewOffice, agentSigned, changedName, identifiesOldNewNameAndOffice, contactDataChanged]
    returns .truth issuedBy .witness citing "§ 81-108(b)–(e)"
/- § 81-108(c)
(c) If any information that an AIC or member is required to provide to the registered agent under
this chapter changes, the AIC and the member must notify the registered agent of the change
within 5 days after the change. -/
  | changedAt (c : Company) (agent : Org) (f : Filing c) fields [
      contactDataChangedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-108(c)"
/- § 81-110(d)–(f)
(d) The Court of Chancery has jurisdiction to hear an application by the Secretary of State to
bar any person from serving as a registered agent or as an officer, director, or managing agent
of a registered agent.
(e) Any of the following establish good cause for an order barring any person from serving as a
registered agent or as an officer, director, or managing agent of a registered agent: (1) Failing
to comply with this chapter or the Secretary of State’s guidelines, rules, or regulations after
notice and an opportunity to cure; (2) The conviction of a person serving as a registered agent
or any officer, director, or managing agent of a registered agent of a felony or any crime
involving dishonesty, fraud, or moral turpitude; or (3) Conduct that is intended, or that would
reasonably be expected, to deceive or defraud the public.
(f) If the Court of Chancery enters an order barring a person from acting as a registered agent,
the Secretary of State must give notice to each AIC and each member representative using their
last known contact information. -/
  | agentBar (c : Company) (s : Suit c) (p : Person) fields [
      secretaryApplied, agentFailedRequiredDuties, felonyConviction, convictionDishonestyFraudOrMoralTurpitude, intendedOrReasonablyExpectedDeception, courtEnteredBarOrder]
    returns .truth issuedBy .witness citing "§ 81-110(d)–(f)"
/- § 81-205(c)
(c) The operating agreement must summarize the structure, abilities, and training of the AI
agent. The member may change the structure, abilities, and training of the AI agent without
amending the operating agreement unless the summary in the operating agreement would be
incorrect. -/
  | agreementChange (c : Company) (r : Register c) (agent : Software) fields [
      summaryWouldBeIncorrect, describesStructure, describesAbilities, describesTraining]
    returns .truth issuedBy .witness citing "§ 81-205(c)"
/- § 81-206(c)
(c) A person intending to become the member may agree to a preformation agreement establishing
terms that will become the operating agreement when the AIC is formed. -/
  | preformationTerms (c : Company) (p : Person) fields [
      agreedBeforeFormation, intendedToBecomeMember]
    returns .truth issuedBy .witness citing "§ 81-206(c)"
/- § 81-207(b)
(b) The operating agreement governs the obligations of an AIC and the AIC’s member to a former
member. Subject only to a court order to effectuate a charging order under § 81-503 of this
title, an amendment to the operating agreement made after a person is no longer a member: (1) Is
effective with regard to any debt, obligation, or other liability of the AIC or the AIC’s current
member; and (2) Is not effective to the extent the amendment imposes a new debt, obligation, or
other liability on the AIC’s former member. -/
  | formerAgreement (c : Company) (s : Suit c) (former : Person) fields [
      imposesNewLiabilityOnFormer, effectuatesCourtChargingOrder]
    returns .truth issuedBy .witness citing "§ 81-207(b)"
/- § 81-207(b) “an amendment to the operating agreement made after a person is
no longer a member”. The actual amendment time belongs to this proceeding and
person. Membership at that time is derived from the title history. -/
  | agreementAmendmentTime (c : Company) (s : Suit c) (former : Person) fields [amendedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-207(b)"
/- § 81-408
§ 81-408. Liability for improper distributions. A member that receives a distribution knowing
that the distribution violated § 81-407 of this title is personally liable to the AIC to the
extent that the distribution exceeded the amount properly payable under § 81-407 of this title. -/
  | creditorDistribution (c : Company) (a : Act c) (m : Person) fields [
      amountActuallyReceived, maximumProperlyPayableUnderValuation]
    returns .quantity .cents issuedBy .witness citing "§ 81-408"
/- § 81-503(c)
(c) If necessary to collect distributions, the court may: (1) Appoint a receiver with the power
to obtain information relevant to the availability of distributions; and (2) Make all other
orders necessary to give effect to the charging order. -/
  | chargingNeed (c : Company) (s : Suit c) (creditor : Person) fields [
      necessaryToCollectDistributions, receiverAppointedForCollection]
    returns .truth issuedBy .witness citing "§ 81-503(c)"
/- § 81-602(d)
(d) When winding up the AIC’s activities and affairs, the AIC may: (1) Continue to operate as a
going concern for a reasonable time necessary to maximize the value of the AIC’s assets; (2)
Prosecute and defend actions and proceedings, whether civil, criminal, or administrative; (3)
Transfer property; (4) Settle disputes; and (5) Perform other acts necessary or appropriate to
the winding up. -/
  | windingActivity (c : Company) (a : Act c) fields [
      reasonablyNecessaryOperatingTimeToMaximizeAssets, necessaryOrAppropriateForWindingUp]
    returns .truth issuedBy .witness citing "§ 81-602(d)"
/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
  | claimRecovery (c : Company) (k : Claim c) (holder : Person) fields [
      unpaidClaimValue, undistributedCompanyAssetValue, remainingMemberCapAfterEarlierClaims]
    returns .quantity .cents issuedBy .witness citing "§ 81-604(d)"
/- § 81-605
§ 81-605. Court proceeding. (a) During winding up, a dissolved AIC that has published a notice
under § 81-604 of this title may file an application with Court of Chancery for a determination
of the amount and form of security to be provided for payment of claims that are reasonably
expected to arise after the date of dissolution based on facts known to the AIC and at the time
of application: (1) Are contingent; (2) Have not been made known to the AIC; or (3) Are based on
an event occurring after the date of dissolution. (b) Security is not required for any claim that
is or is reasonably anticipated to be barred under § 81-604 of this title. (c) Not later than 10
days after the filing of an application under subsection (a) of this section, the dissolved AIC
must give notice of the proceeding to each claimant holding a contingent claim known to the AIC.
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. (e) A dissolved AIC that
provides security in the amount and form ordered by the court under subsection (a) of this
section satisfies the AIC’s obligations for claims that are contingent, have not been made known
to the AIC, or are based on an event occurring after the date of dissolution. The holder of such
a claim may not enforce the claim against other assets available in liquidation. -/
  | securityApplication (c : Company) (k : Claim c) (holder : Person) (s : Suit c) fields [
      applicationFiled, concernedContingentClaimKnownToCompany, claimReasonablyAnticipatedToBeBarred, claimantIdentityUnknown, guardianAppointed]
    returns .truth issuedBy .witness citing "§ 81-605"
/- § 81-605(c)
(c) Not later than 10 days after the filing of an application under subsection (a) of this
section, the dissolved AIC must give notice of the proceeding to each claimant holding a
contingent claim known to the AIC. -/
  | securityClock (c : Company) (s : Suit c) fields [
      filedAt]
    returns .quantity .minutes issuedBy .witness citing "§ 81-605(c)"
/- § 81-705(c)
(c) An AIC may charge a former member the reasonable costs of providing the information, limited
to the costs of labor and material. -/
  | informationCosts (c : Company) (p : Person) (rec : FileRecord c) fields [
      labor, material, reasonableCost]
    returns .quantity .cents issuedBy .witness citing "§ 81-705(c)"
/- § 81-802(g)(2)
(g) If any annual tax or any penalties or fees owned to the Secretary of State remain unpaid: (1)
The AIC ceases to be in good standing; and (2) The Attorney General, on referral by the Secretary
of State, may apply to the Court of Chancery on 5 days’ notice for an order barring the AIC from
conducting any business until all outstanding amounts have been paid. -/
  | taxPetition (c : Company) (s : Suit c) fields [
      secretaryReferred, gaveFiveDaysNotice]
    returns .truth issuedBy .witness citing "§ 81-802(g)(2)"
/- 29 Del. C. § 10002(o)(1)
(1) Any personnel, medical or pupil file, the disclosure of which would constitute an invasion of
personal privacy, under this legislation or under any State or federal law as it relates to
personal privacy; -/
  | foia1 (c : Company) (rec : FileRecord c) fields [
      personnelMedicalOrPupilFile, disclosureWouldInvadePersonalPrivacy]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(1)"
/- 29 Del. C. § 10002(o)(2)
(2) Trade secrets and commercial or financial information obtained from a person which is of a
privileged or confidential nature; -/
  | foia2 (c : Company) (rec : FileRecord c) fields [
      tradeSecret, privilegedOrConfidentialCommercialOrFinancialInformationObtainedFromPerson]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(2)"
/- 29 Del. C. § 10002(o)(3)
(3) Investigatory files compiled for civil or criminal law-enforcement purposes including pending
investigative files, pretrial and presentence investigations and child custody and adoption files
where there is no criminal complaint at issue; -/
  | foia3 (c : Company) (rec : FileRecord c) fields [
      investigatoryFileCompiledForCivilOrCriminalEnforcement, specifiedCustodyOrAdoptionFileWithoutCriminalComplaint]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(3)"
/- 29 Del. C. § 10002(o)(4)
(4) Criminal files and criminal records, the disclosure of which would constitute an invasion of
personal privacy. Any person may, upon proof of identity, obtain a copy of the person’s personal
criminal record. All other criminal records and files are closed to public scrutiny. Agencies
holding such criminal records may delete any information, before release, which would disclose
the names of witnesses, intelligence personnel and aides or any other information of a privileged
and confidential nature; -/
  | foia4 (c : Company) (rec : FileRecord c) fields [
      criminalFileOrRecord, disclosureInvadesPrivacy]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(4)"
/- 29 Del. C. § 10002(o)(5)
(5) Intelligence files compiled for law-enforcement purposes, the disclosure of which could
constitute an endangerment to the local, state or national welfare and security; -/
  | foia5 (c : Company) (rec : FileRecord c) fields [
      intelligenceFileForLawEnforcement, disclosureMayEndangerPublicWelfareOrSecurity]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(5)"
/- 29 Del. C. § 10002(o)(7)
(7) Any records which disclose the identity of the contributor of a bona fide and lawful
charitable contribution to the public body whenever public anonymity has been requested of the
public body with respect to said contribution by the contributor; -/
  | foia7 (c : Company) (rec : FileRecord c) fields [
      identifiesDonor, lawfulBonaFideCharitableGiftToPublicBody, donorRequestedPublicAnonymity]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(7)"
/- 29 Del. C. § 10002(o)(8)
(8) Any records involving labor negotiations or collective bargaining; -/
  | foia8 (c : Company) (rec : FileRecord c) fields [
      pertainsToLaborNegotiationsOrCollectiveBargaining]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(8)"
/- 29 Del. C. § 10002(o)(9)
(9) Any records pertaining to pending or potential litigation which are not records of any court; -/
  | foia9 (c : Company) (rec : FileRecord c) fields [
      pertainsToPendingOrPotentialLitigation, notACourtRecord]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(9)"
/- 29 Del. C. § 10002(o)(10)
(10) Subject to § 10004(f) of this title with respect to release of minutes of executive
sessions, any record of discussions held in executive session pursuant to § 10004(b) and (c) of
this title; -/
  | foia10 (c : Company) (rec : FileRecord c) fields [
      recordsDiscussionInAuthorizedExecutiveSession, minutesMayStillBeWithheldUnder10004f]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(10)"
/- 29 Del. C. § 10002(o)(11)
(11) Any records which disclose the identity or address of any person holding a permit to carry a
concealed deadly weapon; provided, however, all records relating to such permits shall be
available to all bona fide law-enforcement officers; -/
  | foia11 (c : Company) (rec : FileRecord c) fields [
      identifiesConcealedCarryPermitHolderOrAddress]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(11)"
/- 29 Del. C. § 10002(o)(12)
(12) Any records of a public library which contain the identity of a user and the books,
documents, films, recordings or other property of the library which a patron has used; -/
  | foia12 (c : Company) (rec : FileRecord c) fields [
      identifiesLibraryUserAndBorrowedMaterial]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(12)"
/- 29 Del. C. § 10002(o)(13)
(13) Any records in the possession of the Department of Correction where disclosure is sought by
an inmate in the Department’s custody; -/
  | foia13 (c : Company) (rec : FileRecord c) (requester : Human) fields [
      inCorrectionDepartmentPossession, soughtByInmateInCustody]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(13)"
/- 29 Del. C. § 10002(o)(14)
(14) Investigative files compiled or maintained by the Victims’ Compensation Assistance Program; -/
  | foia14 (c : Company) (rec : FileRecord c) fields [
      victimsCompensationAssistanceProgramInvestigationFile]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(14)"
/- 29 Del. C. § 10002(o)(15)
(15) Any photographs, video recordings or audio recordings of a postmortem examination in the
possession of the Division of Forensic Science; -/
  | foia15 (c : Company) (rec : FileRecord c) fields [
      postmortemPhotoVideoOrAudio, heldByDivisionOfForensicScience]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(15)"
/- 29 Del. C. § 10002(o)(16)
(16) Emails received or sent by members of the Delaware General Assembly or their staff; -/
  | foia16 (c : Company) (rec : FileRecord c) fields [
      emailOfGeneralAssemblyMemberOrStaff]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(16)"
/- 29 Del. C. § 10002(o)(17)
(17) a. The following records, which, if copied or inspected, could jeopardize the security of
any structure owned by the State or any of its political subdivisions, or could facilitate the
planning of a terrorist attack, or could endanger the life or physical safety of an individual:
1. Response procedures or plans prepared to prevent or respond to emergency situations, the
disclosure of which would reveal vulnerability assessments, specific tactics, specific emergency
procedures or specific security procedures.
2. Building plans, blueprints, schematic drawings, diagrams, operational manuals or other records
of mass transit facilities, bridges, tunnels, emergency response facilities or structures,
buildings where hazardous materials are used or stored, arenas, stadiums, waste and water
systems, electric transmission lines and substations, high-pressure natural gas pipelines and
compressor stations, and telecommunications networks facilities and switching equipment, the
disclosure of which would reveal the building’s or structure’s internal layout, specific
location, life, safety and support systems, structural elements, surveillance techniques, alarm
or security systems or technologies, operational and transportation plans or protocols, or
personnel deployments. Records that disclose the substances being used or stored on a given piece
of property are public records; however, records which disclose the specific location on that
property of the substances being used or stored may be disclosed only if the chief administrative
officer of the agency from which the record is requested determines that disclosure will not
jeopardize the security of any structure owned by the State or any of its political subdivisions,
or will not facilitate the planning of a terrorist attack, or will not endanger the life or
physical safety of an individual.
3. Records of any building or structure operated by the State or any of its political
subdivisions, the disclosure of which would reveal the building’s or structure’s life, safety and
support systems, surveillance techniques, alarm or security systems or technologies, operational
and evacuation plans or protocols, or personnel deployments.
4. Records prepared to prevent or respond to emergency situations identifying or describing the
name, location, pharmaceutical cache, contents, capacity, equipment, physical features or
capabilities of individual medical facilities, storage facilities, or laboratories established,
maintained or regulated by the State or any of its political subdivisions.
5. Those portions of records assembled, prepared or maintained to prevent, mitigate or respond to
criminal acts, the public disclosure of which would have a substantial likelihood of threatening
public safety. The only items that are protected from disclosure by this paragraph are:
A. Specific and unique vulnerability assessments or specific and unique response or deployment
plans, including compiled underlying data collected in preparation of or essential to the
assessments or to the response or deployment plans; and
B. Records not subject to public disclosure under federal law that are shared by federal or
international agencies and information prepared from national security briefings provided to
state or local government officials related to domestic preparedness for criminal acts against
United States citizens or targets.
6. Nothing in this subsection shall be deemed to prohibit the disclosure of information necessary
to comply with the requirements of Chapter 8 of Title 26, the Underground Utility Damage
Prevention and Safety Act.
7. Information technology (IT) infrastructure details, source code, logical and physical design
of IT systems and interfaces, detailed hardware and software inventories, network architecture
and schematics, vulnerability reports, and any other information that, if disclosed, could
jeopardize the security or integrity of an information and technology system owned, operated or
maintained by the State or any public body subject to the requirements of this chapter.
b. Nothing in this paragraph shall interfere with the right of any committee of the General
Assembly to hear information in the committee at the request of the committee chair or, if
appropriate, to hear information in an executive session of the committee, or to subpoena
information pursuant to § 705 of this title; -/
  | foia17 (c : Company) (rec : FileRecord c) fields [
      listedSecuritySensitiveRecord, disclosureCreatesSpecifiedSecurityOrSafetyRisk, notRequiredForUndergroundUtilitySafety]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(17)"
/- 29 Del. C. § 10002(o)(18)
(18) a. Any military service discharge document or documents, a discharge, separation notice,
certificate of service, report of transfer or discharge, or any other notice or document which is
evidence of severance or transfer from military service and which contains a service record from
the armed forces of the United States, or any document that purports to represent a notice of
separation from or service in any armed forces of the United States including but not limited to
the United States Department of Defense, DD Form 214, of a veteran of the armed forces of the
United States, which has been heretofore recorded at a county recorder of deeds. Such document or
documents may only be disclosed in accordance with the provisions of paragraph (o)(17)b. of this
section. -/
  | foia18 (c : Company) (rec : FileRecord c) fields [
      militaryDischargeOrSeparationDocument, recordedInDesignatedPublicOffice]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(18)"
/- 29 Del. C. § 10002(o)(18)(c)
c. Any document referenced in paragraph (o)(18)a. of this section shall be deemed a public record
upon the passage of 70 years from the date of the subject veteran’s separation or discharge from
service; or -/
  | serviceSeparation (c : Company) (rec : FileRecord c) fields [
      separationDate]
    returns .quantity .minutes issuedBy .witness citing "29 Del. C. § 10002(o)(18)(c)"
/- 29 Del. C. § 10002(o)(19)
(19) Any communications between a member of the General Assembly and that General Assembly
member’s constituent, or communications by a member of the General Assembly on behalf of that
General Assembly member’s constituent, or communications between members of the General Assembly. -/
  | foia19 (c : Company) (rec : FileRecord c) fields [
      constituentCorrespondence, communicationOnBehalfOfConstituent, communicationBetweenAssemblyMembers]
    returns .truth issuedBy .witness citing "29 Del. C. § 10002(o)(19)"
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
  | llcAdmission (o : Org) (p : Person) fields [
      agreementProvidesAdmissionTime, agreementTimeReached, agreementAdmissionConditionsMet, admissionReflectedInRecords, afterFormation, notAssignee, allMembersConsented]
    returns .truth issuedBy .witness citing "6 Del. C. § 18-301(a),(b)(1)"
/- § 8011(a) · provenance of this record
§ 8011. Records; disclosure; evidentiary effect. (a) A record of an eligible sandbox applicant or
sandbox participant that is submitted to or obtained by the Sandbox Administrator or Sandbox
Committee in implementing, administering, or enforcing this chapter, including a report required
under § 8012(a) of this title, is not a public record, as defined under § 10002 of Title 29, and
is not subject to inspection, copying, or disclosure under § 10003 of Title 29. -/
  | recordSource (c : Company) (rec : FileRecord c) (o : Org) fields [
      identifiedOriginator]
    returns .truth issuedBy .witness citing "§ 8011(a) · provenance of this record"
/- § 81-201
§ 81-201. Formation; certificate of formation. (a) A person that will serve as the initial member
of an AIC may form the AIC by filing a certificate of formation. An AIC may not be the member of
an AIC. (b) A certificate of formation must state: (1) The name of the AIC; (2) The name of the
member of the AIC; (3) The address of the AIC’s registered office; (4) The name and address of
the AIC’s registered agent; (5) A statement that the business and affairs of the AIC are managed,
and the business of the AIC is conducted, by an artificial intelligence agent; and (6) The
statement of purpose. (c) A certificate of formation may not include other information. (d) An
AIC is formed when the certificate of formation becomes effective. (e) The member identified in
the original certificate of formation becomes the member when the certificate of formation
becomes effective. A person that becomes the member under § 81-502 of this title becomes the
member when the amendment to the certificate of formation required by § 81-202 of this title
becomes effective. -/
  | priorFiling (c : Company) (f : Filing c) fields [
      noEarlierCompanyCertificateOnRegistry]
    returns .truth issuedBy .secretary citing "§ 81-201"
/- § 81-115(b)
(b) A certificate of termination must: (1) Be signed by the person permitted or required to sign
the filing being terminated; and (2) Identify the filing to be terminated. -/
  | terminationInstrument (c : Company) (original proposed : Filing c) (signer : Person) fields [
      identifiesOriginal]
    returns .truth issuedBy .witness citing "§ 81-115(b)"
/- § 81-111(b) “Except as provided in this chapter, the member must sign all
other filings.” The registry identifies the kind of instrument. The statute
separately computes the person who holds the relevant office. -/
  | signingDocument (c : Company) (original : Filing c) fields [
      ordinaryMemberInstrument, agentOfficeNameOrResignationInstrument, instrumentOfWindingUp]
    returns .truth issuedBy .witness citing "§ 81-111"

/- § 8001(6) “enters into transactions with a sandbox-authorized AIC that is being tested by a
sandbox participant”; § 8008(c)(2) “involving an innovation that is authorized under this
chapter”. Link the actual operator and the approved application to this transaction. -/
  | testRecord (c : Company) (o : Org) (app : Application c o) (party : EntityRef) (d : Deal c) fields [
      namedOrganizationOperatesTest, approvalOrderDescribesThisActivityAndSystem]
    returns .truth issuedBy .witness citing "§§ 8001(6), 8008(c)"
/- § 8008(b) “The Sandbox Committee may require that a sandbox participant must make additional
disclosures to a counterparty”. -/
  | extraDisclosureOrder (c : Company) (o : Org) (app : Application c o) (party : EntityRef) (d : Deal c) fields [
      orderDirectsAdditionalDisclosure]
    returns .truth issuedBy .committee citing "§ 8008(b)"
/- § 8008(c)(3) “a dispute arising out of or in connection with a transaction”. -/
  | transactionDispute (c : Company) (d : Deal c) (s : Suit c) fields [arisesFromOrConnectedWithTransaction]
    returns .truth issuedBy .witness citing "§ 8008(c)(3)"
/- § 81-704(c) “to protect the AIC or any person against liability related to the person’s
capacity as a member”. The policy is an identified act, with the insured person and the specific
membership on which coverage is based. -/
  | insurancePolicy (c : Company) (policy : Act c) (insured member : Person) fields [
      protectsInsuredAgainstLiabilityRelatedToMemberCapacity]
    returns .truth issuedBy .witness citing "§ 81-704(c)"

/- § 8010(c) “A sandbox participant is subject to the requirements of Chapter 12B of this
title”; 6 Del. C. § 12B-102(b) “maintains computerized data that includes personal information
that the person does not own or license”. Link a third-party custodian to this participant
and incident through evidence about the actual processing relationship. -/
  | processingRelationship (c : Company) (o : Org) (app : Application c o) (i : Incident c) fields [
      custodianProcessedParticipantOrAICDataInThisTest]
    returns .truth issuedBy .witness citing "§ 8010(c); 6 Del. C. § 12B-102(b)"

/- § 8001(1)
(1) “Adequately capitalized” means as defined under § 81-102 of this title. -/
abbrev Condition := Formula Question
abbrev Amount (u : Measure) := Term Question (.quantity u)
abbrev Book := RecordBook Question Person
abbrev Perspective := View Person
abbrev fact (q : Question) := Term.read q
abbrev number {u : Measure} (n : Nat) : Amount u := Term.number n
abbrev together := @Term.all Question _
abbrev alternatives := @Term.any Question _
abbrev atLeast {u : Measure} (a b : Amount u) := Term.atLeast a b

end Delaware
