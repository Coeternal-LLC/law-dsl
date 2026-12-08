import Law.Delaware.Vocabulary.Evidence

namespace Delaware
open Legislation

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
def llcCertificate (o : Org) : Condition :=
  under "6 Del. C. § 18-201(a),(d),(e)" define "required contents of certificate of LLC formation" as
    fact (.llcCertificateEntry o .executedByAuthorizedPerson) AND
    fact (.llcCertificateEntry o .statesLLCName) AND
    fact (.llcCertificateEntry o .givesRegisteredOfficeAddress) AND
    fact (.llcCertificateEntry o .namesRegisteredAgent) AND
    fact (.llcCertificateEntry o .agreementEnteredOrExisting)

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
def lpCertificate (o : Org) : Condition :=
  under "6 Del. C. § 17-201(a),(d),(e)" define "required contents of certificate of limited partnership" as
    fact (.lpCertificateEntry o .allGeneralPartnersExecuted) AND
    fact (.lpCertificateEntry o .statesPartnershipName) AND
    fact (.lpCertificateEntry o .givesRegisteredOfficeAddress) AND
    fact (.lpCertificateEntry o .namesRegisteredAgent) AND
    fact (.lpCertificateEntry o .namesAndAddressesOfAllGeneralPartners) AND
    fact (.lpCertificateEntry o .agreementEnteredOrExisting)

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
def trustCertificate (o : Org) : Condition :=
  under "12 Del. C. § 3810(a)(1),(2)" define "required contents of certificate of trust" as
    fact (.trustCertificateEntry o .statesTrustName) AND
    fact (.trustCertificateEntry o .namesAtLeastOneQualifiedTrustee) AND
    fact (.trustCertificateEntry o .givesTrusteeDelawareAddress) AND
    fact (.trustCertificateEntry o .governingInstrumentAdopted) AND (NOT (fact (.trustCertificateEntry o .futureTimeSpecified)) OR
      fact (.trustCertificateEntry o .statesCertainFutureTime))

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
def stockCertificate (o : Org) : Condition :=
  under "8 Del. C. § 102(a)" define "required contents of certificate of incorporation" as
    fact (.stockCertificateEntry o .nameAuthorizedUnderParagraphOne) AND
    fact (.stockCertificateEntry o .registeredOfficeAndAgent) AND
    fact (.stockCertificateEntry o .businessPurpose) AND
    fact (.stockCertificateEntry o .incorporatorsNamesAndMailingAddresses) AND
      (NOT (fact (.stockCertificateEntry o .incorporatorPowersEndOnFiling)) OR fact (.stockCertificateEntry o .initialDirectorsNamedWithMailingAddresses)) AND
    .ifElse (fact (.stockCertificateEntry o .nonstock)) (fact (.stockCertificateEntry o .nonstockStatusAndConditionsOfMembership))
     (.ifElse (fact (.stockCertificateEntry o .oneClass)) (fact (.stockCertificateEntry o .sharesAndParOrNoPar)) (fact (.stockCertificateEntry o .multiclassTotalSharesNumbersParDesignationsPreferencesRights)))

/- 6 Del. C. §§ 17-201(b), 18-201(b); 12 Del. C. § 3810(a)(2); 8 Del. C. § 103(d)
(d) Any instrument filed in accordance with subsection (c) of this section shall be effective
upon its filing date. Any instrument may provide that it is not to become effective until a
specified time subsequent to the time it is filed, but such time shall not be later than a time
on the ninetieth day after the date of its filing. If any instrument filed in accordance with
subsection (c) of this section provides for a future effective date or time and if the
transaction is terminated or its terms are amended to change the future effective date or time
prior to the future effective date or time, the instrument shall be terminated or amended by the
filing, prior to the future effective date or time set forth in such instrument, of a certificate
of termination or amendment of the original instrument, executed in accordance with subsection
(a) of this section, which shall identify the instrument which has been terminated or amended and
shall state that the instrument has been terminated or the manner in which it has been amended. -/
def organicCertificateEffective (o : Org) (form : OrganicForm) : Condition :=
  under "6 Del. C. §§ 17-201(b), 18-201(b); 12 Del. C. § 3810(a)(2); 8 Del. C. § 103(d)" define "organic certificate has reached its effective date" as
    let filed := fact (.organicFilingClock o form .filedAt)
    let future := fact (.organicFilingClock o form .specifiedEffectiveAt)
    let deferred := fact (.organicFilingTiming o form .laterTimeSpecifiedInInstrument)
    let leadTime := match form with
      | .corporation =>
        atLeast (.plus (.dayStart filed) (number (90 * 1440))) (.dayStart future) AND
        NOT (fact (.delawareCorporationEntry o .terminationCertificateFiledBeforeDeferredEffect))
      | _ => Term.literal true
    atLeast .clock filed AND .ifElse deferred (atLeast .clock future AND .less filed future AND leadTime) (.literal true)

/- 8 Del. C. § 103(a)(1),(b)(2)
(1) The certificate of incorporation, and any other instrument to be filed before the election of
the initial board of directors if the initial directors were not named in the certificate of
incorporation, shall be signed by the incorporator or incorporators (or, in the case of any such
other instrument, such incorporator's or incorporators' successors and assigns). (2) The
signature, without more, of the person or persons signing the instrument, in which case such
signature or signatures shall constitute the affirmation or acknowledgment of the signatory,
under penalties of perjury, that the instrument is such person's act and deed or the act and deed
of the corporation, and that the facts stated therein are true. -/
def executedIncorporation (o : Org) : Condition :=
  under "8 Del. C. § 103(a)(1),(b)(2)" define "certificate executed and acknowledged by the incorporators" as
    fact (.delawareCorporationEntry o .incorporatingPersonsSignedInitialCertificate)

end Delaware
