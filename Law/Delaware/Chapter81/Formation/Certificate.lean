import Law.Delaware.Calendar
import Law.Delaware.Chapter80.Admission.Approval
import Law.Delaware.Chapter81.General.FilingDates
import Law.Delaware.Chapter81.General.Names
import Law.Delaware.Chapter81.General.OfficeQualifications
import Law.Delaware.Chapter81.General.Records

namespace Delaware
open Legislation

/- § 81-113
§ 81-113. Filing requirements. (a) Every filing must: (1) Be required or permitted by this
chapter; (2) Be physically delivered in written form, except to the extent the Secretary of State
permits electronic delivery; (3) Be written in English, with numbers in Arabic or Roman numerals;
(4) Be signed; and (5) Identify the name and capacity of the signer. (b) The filer must pay the
filing fee the Secretary of State requires, plus any fee, tax, interest, or penalty required by
law of this State or any guideline, rule, or regulation established by the Secretary of State. -/
def filingFormalities (c : Company) (f : Filing c) (p : Person) (r : FileRecord c) : Condition :=
  under "§ 81-113" define "filing and its signer" as
    fact (.filingRecord c f r .isTextOfFiling) AND
    (fact (.filingDelivery c f p .deliveredInWriting) OR (fact (.filingDelivery c f p .deliveredElectronically) AND
      fact (.filingDelivery c f p .secretaryPermitsElectronic))) AND
    fact (.filingDelivery c f p .englishLanguage) AND
    fact (.filingDelivery c f p .arabicOrRomanNumerals) AND
    fact (.filingDelivery c f p .identifiesSignerNameAndCapacity) AND
    fact (.filingDelivery c f p .requiredFeesAndTaxesPaid) AND signedBy c p r

/- § 81-102(27)
“Statement of purpose” means a reasonably detailed description of the nature,
purpose, and scope of the business of the AIC. -/
def statementOfPurpose (c : Company) (f : Formation c) : Condition :=
  under "§ 81-102(27)" define "statement of purpose" as
    let statement := f.text.statementOfPurpose
    .literal ([statement.nature, statement.purpose, statement.scope].all
      (fun component => !component.trimAscii.isEmpty)) AND
    fact (.filedText c f .reasonablyDetailedDescription)

/- § 81-201(a)–(e)
(a) A person that will serve as the initial member of an AIC may form the AIC by filing a
certificate of formation. An AIC may not be the member of an AIC.
(b) A certificate of formation must state: (1) The name of the AIC; (2) The name of the member of
the AIC; (3) The address of the AIC’s registered office; (4) The name and address of the AIC’s
registered agent; (5) A statement that the business and affairs of the AIC are managed, and the
business of the AIC is conducted, by an artificial intelligence agent; and (6) The statement of
purpose.
(c) A certificate of formation may not include other information.
(d) An AIC is formed when the certificate of formation becomes effective.
(e) The member identified in the original certificate of formation becomes the member when the
certificate of formation becomes effective. A person that becomes the member under § 81-502 of
this title becomes the member when the amendment to the certificate of formation required by §
81-202 of this title becomes effective. -/
def formed (c : Company) (f : Formation c) : Condition :=
  under "§§ 81-101(b), 81-201(d), 8006(f)" define "AIC formed on the effective certificate following official authorization" as
    effectiveFiling c f.certificate AND
    .asOf (filingEffectiveTime c f.certificate) (
      canServe (.organization f.founder) AND authorizedToCreate c f.founder f.application AND
      permittedName f.text.companyName AND
      qualifiedRegisteredAgent f.text.registeredAgent AND filingFormalities c f.certificate f.signer f.record AND
      (.literal (f.signer == .organization f.founder) OR
       (fact (.filedText c f .signedAsAuthorizedAgent) AND fact (.filedText c f .authorityAffirmedOnRecord))) AND
      fact (.filedText c f .matchesActualCertificateNoOtherInformation) AND
      fact (.filedText c f .identifiesNamedMember) AND
      fact (.filedText c f .identifiesAgentAtAddress) AND
      fact (.filedText c f .officeInDelaware) AND
      fact (.filedText c f .differsFromCompanyAndMemberPrincipalPlace) AND
      statementOfPurpose c f)

/- § 81-101(b); § 8006(f)
(b) This chapter is subject in all respects to the Regulatory Sandbox Act.
(f) If the Sandbox Committee approves an eligible sandbox applicant’s application to participate
in the regulatory sandbox, the Sandbox Administrator shall authorize the eligible sandbox
applicant to create an AIC under Chapter 81 of this title and, on the creation of the AIC under
Chapter 81 of this title, issue the eligible sandbox applicant a registration number for the AIC. -/
def permittedToForm (c : Company) (f : Formation c) : Condition :=
  under "§ 81-101(b); § 8006(f)" define "prospective authority to form an AIC" as
    sandboxOpen AND lawfulApplicantAuthorization c f.founder f.application

end Delaware
