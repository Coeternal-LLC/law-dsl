import Law.Authorities.Delaware.EntityCertificates
import Law.Delaware.OpenQuestions

namespace Delaware
open Legislation

/- 6 Del. C. § 18-201(a),(b),(e)
(b) A limited liability company is formed at the time of the filing of the initial certificate of
formation in the office of the Secretary of State or at any later date or time specified in the
certificate of formation if, in either case, there has been substantial compliance with the
requirements of this section. A limited liability company formed under this chapter shall be a
separate legal entity, the existence of which as a separate legal entity shall continue until
cancellation of the limited liability company’s certificate of formation. -/
def delawareLLC (o : Org) : Condition :=
  under "6 Del. C. § 18-201(a),(b),(e)" define "Delaware LLC" as
    fact (.delawareLLCEntry o .initialCertificateFiled) AND
    organicCertificateEffective o .limitedLiabilityCompany AND
    NOT (fact (.delawareLLCEntry o .cancellationCertificateOnRegister)) AND
    (llcCertificate o OR OpenQuestion.term .llcCompliance)

/- 6 Del. C. § 17-201(a),(b),(e)
(b) A limited partnership is formed at the time of the filing of the initial certificate of
limited partnership in the Office of the Secretary of State or at any later date or time
specified in the certificate of limited partnership if, in either case, there has been
substantial compliance with the requirements of this section. A limited partnership formed under
this chapter shall be a separate legal entity, the existence of which as a separate legal entity
shall continue until cancellation of the limited partnership’s certificate of limited
partnership. -/
def delawareLP (o : Org) : Condition :=
  under "6 Del. C. § 17-201(a),(b),(e)" define "Delaware limited partnership" as
    fact (.delawareLPEntry o .initialCertificateFiled) AND
    organicCertificateEffective o .limitedPartnership AND
    NOT (fact (.delawareLPEntry o .cancellationCertificateOnRegister)) AND
    (lpCertificate o OR OpenQuestion.term .lpCompliance)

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
def delawareTrust (o : Org) : Condition :=
  under "12 Del. C. § 3810(a)" define "Delaware statutory trust" as
    fact (.delawareTrustEntry o .initialCertificateFiled) AND
    organicCertificateEffective o .statutoryTrust AND
    NOT (fact (.delawareTrustEntry o .cancellationCertificateOnRegister)) AND
    (trustCertificate o OR OpenQuestion.term .trustCompliance)

/- 8 Del. C. § 106
Upon the filing with the Secretary of State of the certificate of incorporation, executed and
acknowledged in accordance with § 103 of this title, the incorporator or incorporators who signed
the certificate, and such incorporator's or incorporators' successors and assigns, shall, from
the date of such filing, be and constitute a body corporate, by the name set forth in the
certificate, subject to § 103(d) of this title and subject to dissolution or other termination of
its existence as provided in this chapter. -/
def delawareCorporation (o : Org) : Condition :=
  under "8 Del. C. § 106" define "Delaware corporation" as
    fact (.delawareCorporationEntry o .initialCertificateFiled) AND
    organicCertificateEffective o .corporation AND
    NOT (fact (.delawareCorporationEntry o .dissolvedOrExistenceTerminated)) AND
    executedIncorporation o AND stockCertificate o

end Delaware
