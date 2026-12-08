import Law.Delaware.Chapter81.WindingUp.Dissolution
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-603(a)
(a) During winding up, the AIC may give written notice of the AIC’s dissolution to the AIC’s
known claimants. The notice must: (1) Specify the information required to be included in a claim;
(2) State that a claim must be in writing; (3) Provide a method for submitting the claim; (4)
State the deadline for receiving claims, which may not be less than 120 days after the date the
notice is received by the claimant; and (5) State that the claim will be barred if not received
by the deadline. -/
def properClaimNotice (c : Company) (k : Claim c) (holder : Person) : Condition :=
  under "§ 81-603(a)" define "written notice to this claimant" as
    fact (.claimNotice c k holder .receivedWrittenDissolutionNotice) AND
    fact (.claimNotice c k holder .specifiesRequiredInformation) AND
    fact (.claimNotice c k holder .requiresWriting) AND
    fact (.claimNotice c k holder .providesSubmissionMethod) AND
    fact (.claimNotice c k holder .statesDeadline) AND
    fact (.claimNotice c k holder .warnsOfBar) AND atLeast (fact (.claimDates c k holder .submissionDeadline)) (.plus (fact (.claimDates c k holder .noticeReceivedAt)) (number (120*1440)))

/- § 81-603(b)–(d)
(b) A claim against a dissolved AIC is barred if notice has been properly given and the claim is
not received by the specified deadline.
(c) During winding up, the dissolved AIC may give written notice to a claimant that a timely
claim has been rejected. If the claimant does not commence an action against the AIC to enforce
the claim within 90 days after the claimant receives the notice, the claim is barred.
(d) This section does not apply to a claim based on an event occurring after the date of
dissolution or a liability that on that date is contingent. -/
def knownClaimBar (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) : Condition :=
  under "§ 81-603(b)–(d)" define "claim barred on personal notice or rejection" as
    dissolution c r m petitioner s AND
    NOT (fact (.claimNotice c k holder .eventAfterDissolution) OR fact (.claimNotice c k holder .contingentAtDissolution)) AND
    ((properClaimNotice c k holder AND .less (fact (.claimDates c k holder .submissionDeadline)) .clock AND
      NOT (fact (.claimNotice c k holder .claimReceivedByDeadline))) OR
     (fact (.claimNotice c k holder .timelyClaimRejectedInWriting) AND .less (.plus (fact (.claimDates c k holder .rejectionReceivedAt)) (number (90*1440))) .clock AND
       NOT (fact (.claimNotice c k holder .enforcementActionWithin90Days))))

/- § 81-102(20)
(20) “Newspaper of general circulation” means a publication, whether in print or electronic
format, that is issued at regular intervals for the dissemination of news and information of a
general and public interest and that is made available to the public within a defined geographic
area and is not limited to a particular trade, profession, or class of persons. -/
def newspaper (c : Company) (rec : FileRecord c) : Condition :=
  under "§ 81-102(20)" define "newspaper of general circulation" as
    fact (.publication c rec .regularIntervals) AND
    fact (.publication c rec .generalNewsAndInformation) AND
    fact (.publication c rec .geographicallyAvailableToPublic) AND NOT (fact (.publication c rec .tradeProfessionOrClassLimited))

/- § 81-604(a),(b)
(a) During winding up, the dissolved AIC may publish notice of the AIC’s dissolution and ask
persons having claims against the AIC to present them in accordance with the notice.
(b) The notice of dissolution must: (1) Be published at least once in a newspaper of general
circulation in this State; (2) Describe the information that a claim must provide, state that the
claim must be in writing, and provide a method for submitting the claim and (3) State that a
claim against the AIC is barred unless the claimant files an action to enforce the claim not
later than 3 years after publication of the notice. -/
def publishedNotice (c : Company) (rec : FileRecord c) : Condition :=
  under "§ 81-604(a),(b)" define "published notice of dissolution" as
    newspaper c rec AND fact (.publication c rec .publishedInDelaware) AND
    fact (.publication c rec .requiresWriting) AND
    fact (.publication c rec .providesSubmissionMethod) AND
    fact (.publication c rec .describesRequiredInformation) AND
    fact (.publication c rec .warnsOfThreeYearBar)

/- § 81-604(c)
(c) If a dissolved AIC complies with this section, then the following claims are barred unless
the claimant commences an action to enforce the claim not later than 3 years after the
publication date of the notice: (1) A claimant that did not receive notice in a record under §
81-603 of this title; (2) A claimant whose claim was timely sent to AIC but not acted on; and (3)
A claimant whose claim is contingent at, or based on an event occurring after, the date of
dissolution. -/
def publishedClaimBar (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) (rec : FileRecord c) : Condition :=
  under "§ 81-604(c)" define "three-year bar for other claims" as
    dissolution c r m petitioner s AND publishedNotice c rec AND fact (.claimPublication c k holder rec .thisNoticeApplies) AND
    (NOT (fact (.claimNotice c k holder .receivedWrittenDissolutionNotice)) OR
      fact (.claimPublication c k holder rec .timelyClaimNotActedOn) OR fact (.claimNotice c k holder .eventAfterDissolution) OR
      fact (.claimNotice c k holder .contingentAtDissolution)) AND
    .less (.shiftMonths (fact (.claimDates c k holder .publishedAt)) 36) .clock AND
      NOT (fact (.claimPublication c k holder rec .enforcementWithinThreeYears))

/- § 81-605(e)
(e) A dissolved AIC that provides security in the amount and form ordered by the court under
subsection (a) of this section satisfies the AIC’s obligations for claims that are contingent,
have not been made known to the AIC, or are based on an event occurring after the date of
dissolution. The holder of such a claim may not enforce the claim against other assets available
in liquidation. -/
def claimLimitedToSecurity (c : Company) (k : Claim c) (holder : Person) (s : Suit c) : Condition :=
  under "§ 81-605(e)" define "claim limited to the court-ordered security" as
    fact (.claimSecurity c k holder s .securityInCourtOrderedAmountAndForm) AND
      (fact (.claimNotice c k holder .contingentAtDissolution) OR fact (.claimNotice c k holder .eventAfterDissolution) OR
      fact (.claimSecurity c k holder s .unknownToCompany))

/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
def unbarredClaim (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) (rec : FileRecord c) : Condition :=
  under "§ 81-604(d)" define "claim enforceable after winding up subject to caps" as
    dissolution c r m petitioner s AND NOT (knownClaimBar c r m petitioner s k holder OR
      publishedClaimBar c r m petitioner s k holder rec)

/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
def enforceOnCompany (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) (rec : FileRecord c) : Norm :=
  { (provision "§ 81-604(d)" when
    actInForce AND (unbarredClaim c r m petitioner s k holder rec)
  yields .may forAct ⟨c, .person holder, .person (.company c), .recoverFromUndistributedAssets k⟩) with amount := some (let cap := fact (.claimRecovery c k holder .undistributedCompanyAssetValue); let amount := fact (.claimRecovery c k holder .unpaidClaimValue); .ifElse (.less amount cap) amount cap) }

/- § 81-604(d)
(d) A claim not barred under this section or § 81-603 of this title may be enforced: (1) Against
a dissolved AIC to the extent of the AIC’s undistributed assets; and (2) Against the member to
the extent of the assets distributed to the member after dissolution, but the member’s total
liability for all claims cannot exceed the total value of the assets distributed to the member
after dissolution. -/
def enforceOnMember (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) (rec : FileRecord c) : Norm :=
  { (provision "§ 81-604(d)" when
    actInForce AND (unbarredClaim c r m petitioner s k holder rec AND member c r m)
  yields .may forAct ⟨c, .person holder, .person m, .recoverFromPostDissolutionDistributions k⟩) with amount := some (let cap := fact (.claimRecovery c k holder .remainingMemberCapAfterEarlierClaims); let amount := fact (.claimRecovery c k holder .unpaidClaimValue); .ifElse (.less amount cap) amount cap) }

/- § 81-605(a),(b)
(a) During winding up, a dissolved AIC that has published a notice under § 81-604 of this title
may file an application with Court of Chancery for a determination of the amount and form of
security to be provided for payment of claims that are reasonably expected to arise after the
date of dissolution based on facts known to the AIC and at the time of application: (1) Are
contingent; (2) Have not been made known to the AIC; or (3) Are based on an event occurring after
the date of dissolution.
(b) Security is not required for any claim that is or is reasonably anticipated to be barred
under § 81-604 of this title. -/
def applyForSecurity (c : Company) (r : Register c) (m petitioner : Person) (s : Suit c) (k : Claim c) (holder : Person) (rec : FileRecord c) : Norm :=
  provision "§ 81-605(a),(b)" when
    actInForce AND (dissolution c r m petitioner s AND publishedNotice c rec AND
      fact (.claimSecurity c k holder s .reasonablyExpectedAfterDissolution) AND fact (.claimSecurity c k holder s .basedOnKnownFacts) AND
      (fact (.claimNotice c k holder .contingentAtDissolution) OR fact (.claimNotice c k holder .eventAfterDissolution) OR
      fact (.claimSecurity c k holder s .unknownToCompany)) AND NOT (publishedClaimBar c r m petitioner s k holder rec OR
      fact (.securityApplication c k holder s .claimReasonablyAnticipatedToBeBarred)))
  yields .may forAct ⟨c, .person (.company c), .chancery, .applyForCourtDeterminationOfSecurity k⟩

/- § 81-605(c)
(c) Not later than 10 days after the filing of an application under subsection (a) of this
section, the dissolved AIC must give notice of the proceeding to each claimant holding a
contingent claim known to the AIC. -/
def notifyContingentClaimant (c : Company) (k : Claim c) (holder : Person) (s : Suit c) : Norm :=
  { (provision "§ 81-605(c)" when
    actInForce AND (fact (.securityApplication c k holder s .applicationFiled) AND
      fact (.securityApplication c k holder s .concernedContingentClaimKnownToCompany))
  yields .must forAct ⟨c, .person (.company c), .person holder, .giveNoticeOfSecurityProceeding s⟩) with schedule := .byTime (.plus (fact (.securityClock c s .filedAt)) (number (10*1440))) }

/- § 81-605(d)
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. -/
def appointGuardian (c : Company) (k : Claim c) (holder : Person) (s : Suit c) : Norm :=
  provision "§ 81-605(d)" when
    actInForce AND (fact (.securityApplication c k holder s .applicationFiled) AND
      fact (.securityApplication c k holder s .claimantIdentityUnknown))
  yields .may forAct ⟨c, .chancery, .public, .appointGuardianForUnidentifiedClaimants s⟩

/- § 81-605(d)
(d) In a proceeding under this section, the court may appoint a guardian ad litem to represent
all claimants whose identities are unknown. The dissolved AIC must pay the reasonable fees and
expenses of the guardian, including all reasonable expert witness fees. -/
def payGuardian (c : Company) (k : Claim c) (holder : Person) (s : Suit c) : Norm :=
  provision "§ 81-605(d)" when
    actInForce AND (fact (.securityApplication c k holder s .guardianAppointed))
  yields .must forAct ⟨c, .person (.company c), .chancery, .payReasonableGuardianAndExpertWitnessExpenses s⟩

end Delaware
