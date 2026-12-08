import Law.Core.Language

namespace Delaware
open Legislation

/- § 81-903 “other provisions or applications ... which can be given effect”.
   This closed vocabulary records localized open legal questions. Both the ordinary
   evaluator and the drafting audit use the same citation and explanation. -/
inductive OpenQuestion where
  | llcCompliance
  | lpCompliance
  | trustCompliance
  | otherPerson
  | companyAsPerson
  | managerAsPerson
  | applicantQualification
  | applicantCapital
  | correctedTitle
  | unboundedDerivation
  | agreementReference
  | perpetualAfterExpiry
  | dutiesAfterExpiry
  | administratorDissolution
  | historicalTerminationSigner
  deriving DecidableEq, Repr

namespace OpenQuestion
/- § 81-903 “If any provision ... or its application to any person or circumstance is held invalid”. -/
def source : OpenQuestion → String × String
  /- 6 Del. C. § 18-201(b) — if, in either case, there has been substantial compliance with the requirements of this section. -/
  | .llcCompliance => ("6 Del. C. § 18-201(b)", "Defective instrument. A legal basis for substantial compliance is required.")
  /- 6 Del. C. § 17-201(b) — if, in either case, there has been substantial compliance with the requirements of this section. -/
  | .lpCompliance => ("6 Del. C. § 17-201(b)", "Defective instrument. A legal basis for substantial compliance is required.")
  /- 12 Del. C. § 3810(a)(2) — if, in either case, there has been substantial compliance with the requirements of this section. -/
  | .trustCompliance => ("12 Del. C. § 3810(a)(2)", "Defective instrument. A legal basis for substantial compliance is required.")
  /- 1 Del. C. § 302(15) — “Person” and “whoever” respectively include corporations, companies, associations, firms, partnerships, societies and joint-stock companies, as well as individuals. -/
  | .otherPerson => ("1 Del. C. § 302(15)", "The enumeration is inclusive. Other legal status requires its own authority.")
  /- § 81-102(3) — “Artificial intelligence company” or “AI company” or “AIC” means a company formed under this chapter. -/
  | .companyAsPerson => ("§ 81-102(3)", "Company formation must be established in the company register.")
  /- § 81-102(22)(b) — When used with respect to the manager, an AI agent. -/
  | .managerAsPerson => ("§ 81-102(22)(b)", "The use of person for software requires the manager context.")
  /- § 8005(b)(2) — Is otherwise qualified to be a member of an artificially intelligent company under Chapter 81 of this title. -/
  | .applicantQualification => ("§ 8005(b)(2)", "The expression “artificially intelligent company” is undefined.")
  /- § 8005(c)(9) — Proof that the eligible sandbox applicant is adequately capitalized and that the AIC, if authorized by the Sandbox Committee, will be adequately capitalized. -/
  | .applicantCapital => ("§ 8005(c)(9)", "The applicant is an organization. The definition of adequately capitalized requires an AIC.")
  /- § 81-116(d) × § 81-502 — except for purposes of § 81-103(d) of this title and as to persons relying on the uncorrected filing and adversely affected by the correction or nullification. -/
  | .correctedTitle => ("§ 81-116(d) × § 81-502", "Reconstruction of title after correction must account for intervening transfers and each person’s reliance.")
  /- § 81-103(e) — An AI Agent and the AIC are presumed to know a fact that the AI Agent possesses, retains, or can derive from the structure, abilities, and training of the AI Agent. -/
  | .unboundedDerivation => ("§ 81-103(e)", "Derivability beyond supplied constructive evidence is unresolved.")
  /- § 81-207(c) — If a filing contains a provision that would be ineffective under § 81-205(c) of this title if contained in the operating agreement, the provision is ineffective. -/
  | .agreementReference => ("§ 81-207(c)", "The cited § 81-205(c) concerns the AI summary. The list of prohibited terms is in (d).")
  /- Draft § 5 × § 81-203(c) — Subject to any limitations imposed by other law of this State, an AIC has perpetual duration. -/
  | .perpetualAfterExpiry => ("Draft § 5 × § 81-203(c)", "The bill supplies no transition rule for a company of perpetual duration.")
  /- § 8009(c) × draft § 5 — This Act expires 36 months after this Act’s enactment into law, unless extended by subsequent action of the General Assembly. -/
  | .dutiesAfterExpiry => ("§ 8009(c) × draft § 5", "The bill specifies no successor regime for ongoing duties.")
  /- § 8009(e)(1) × § 81-601(a) — § 81-601. Events causing dissolution. -/
  | .administratorDissolution => ("§ 8009(e)(1) × § 81-601(a)", "The administrator may order dissolution. The list of dissolution events omits this order.")

  /- § 81-115(b)(1) “Be signed by the person permitted or required to sign the filing being terminated”. -/
  | .historicalTerminationSigner => ("§§ 81-111, 81-115(b)(1)", "A recorded termination outside the direct initial-member route requires reconstruction of the original signing capacity. The bare historical instrument does not carry that history.")

/- § 81-207(c) “ineffective under § 81-205(c)”. An unresolved reference has a sort
   in its enclosing provision. Applications cannot supply a receipt for it. -/
def term {Q} [Signature Q] {t : Ty} (q : OpenQuestion) : Term Q t :=
  .gap q.source.1 q.source.2

/- § 81-903 “any provision ... or its application”. Enumerate each open branch,
   including branches outside the facts selected for the demonstration. -/
def all : List OpenQuestion := [
  .llcCompliance, .lpCompliance, .trustCompliance,
  .otherPerson, .companyAsPerson, .managerAsPerson,
  .applicantQualification, .applicantCapital, .correctedTitle,
  .unboundedDerivation, .agreementReference, .perpetualAfterExpiry,
  .dutiesAfterExpiry, .administratorDissolution, .historicalTerminationSigner]

/- § 81-903 “any provision”. The kernel checks that every constructor appears in the audit. -/
theorem exhaustive (q : OpenQuestion) : q ∈ all := by
  cases q <;> decide

end OpenQuestion
end Delaware
