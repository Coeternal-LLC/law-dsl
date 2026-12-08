import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

/- 6 Del. C. § 2534(a)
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
def tradePracticeExcluded (c : Company) (a : Act c) : Condition :=
  under "6 Del. C. § 2534(a)" define "exclusions from the deceptive practices act" as
    (fact (.tradeException c a .compliesWithApplicableRegulatoryAuthority) AND
     fact (.tradeException c a .satisfiesBoardAndConsumerLawProviso)) OR
    (fact (.tradeException c a .disseminatesAsPublisherOrBroadcaster) AND
     fact (.tradeException c a .lacksKnowledgeOfDeception)) OR fact (.tradeException c a .pendingApril191965)

/- 6 Del. C. §§ 2532(a), 2534(b)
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
def deceptiveTradePractice (c : Company) (a : Act c) : Condition :=
  under "6 Del. C. §§ 2532(a), 2534(b)" define "deceptive trade practice" as
    fact (.tradePractice c a .inCourseOfBusinessVocationOrOccupation) AND NOT (tradePracticeExcluded c a) AND
    (fact (.tradePractice c a .passesOff) OR
    fact (.tradePractice c a .deceptiveOrigin) OR
    fact (.tradePractice c a .falseCharacteristics) OR
    fact (.tradePractice c a .usedGoodsAsNew) OR
    fact (.tradePractice c a .misstatesQuality) OR
    fact (.tradePractice c a .falseDisparagement) OR
    fact (.tradePractice c a .advertisesWithoutIntent) OR
    fact (.tradePractice c a .baitSupplyWithoutLimitation) OR
    fact (.tradePractice c a .falsePriceReduction) OR
    fact (.tradePractice c a .otherSimilarConfusion) OR
    ((fact (.tradePractice c a .likelySourceConfusion) OR
    fact (.tradePractice c a .likelyAffiliationConfusion)) AND NOT (fact (.tradeException c a .pre1965MarkUnabandonedGoodFaithOtherwiseLawful))))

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
def unlawfulConsumerPractice (c : Company) (a : Act c) : Condition :=
  under "6 Del. C. § 2513" define "unlawful consumer practice" as
    ((fact (.consumerPractice c a .connectedToSaleLeaseReceiptOrAdvertisement) AND
    (fact (.consumerPractice c a .deception) OR
    fact (.consumerPractice c a .fraud) OR
    fact (.consumerPractice c a .falsePretense) OR
    fact (.consumerPractice c a .falsePromise) OR
    fact (.consumerPractice c a .misrepresentation) OR
    fact (.consumerPractice c a .unfairPractice) OR
    (fact (.consumerPractice c a .concealedSuppressedOrOmittedMaterialFact) AND
      fact (.consumerPractice c a .intentOthersRely)))) OR
    ((fact (.consumerPractice c a .floralLocalForwardOutsideAreaNotContiguous) OR
      fact (.consumerPractice c a .floralFictitiousNameMisrepresentsPlace)) AND fact (.consumerPractice c a .supplierLocalityAndStateOmitted))) AND
    NOT (fact (.consumerPractice c a .innocentPublisher) OR fact (.consumerPractice c a .ftcSubjectAndCompliant) OR
     (fact (.consumerPractice c a .utilityOrInsuranceJurisdiction) AND NOT (fact (.consumerPractice c a .communityOwnedEnergyUnder1014))))

end Delaware
