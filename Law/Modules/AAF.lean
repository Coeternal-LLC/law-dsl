import Law.Library.Attribution

namespace AAF
open Legislation

/-- Public references are local to the issuing directory. Each presentation
has its own verifier and occasion. An escrow mapping is separate private data. -/
structure Credential (Directory : Type) where
  directory : Directory
  id : Nat
  deriving Repr, DecidableEq
structure Presentation (Directory Counterparty Transaction : Type) where
  credential : Credential Directory
  verifier : Counterparty
  transaction : Transaction
  challenge : Nat
  deriving Repr, DecidableEq

/-- Directory-side record. Registration persists under its own ID when an
agent presents multiple credentials. Only the escrow route exposes its link. -/
structure Registration (Directory Principal Agent : Type) where
  directory : Directory
  serial : Nat
  principal : Principal
  agent : Agent
  deriving Repr, DecidableEq

def mayRegister {Q R} [Signature Q] (principalProofed authenticatedInstruction representativePower :
    R → Formula Q) (r : R) : Formula Q :=
  under "AAF PV-1, PV-2, PV-5, AG-2" define "authenticated registration for a legal entity" as
    principalProofed r AND authenticatedInstruction r AND representativePower r

abbrev Minutes (Q : Type) [Signature Q] := Term Q (.quantity .minutes)

/-- Credential verifier inputs. The status source authenticates a directory
snapshot as of its stated minute. The validity interval is half-open. -/
structure Verification (Q : Type) [Signature Q] (P : Type) where
  directorySignature : P → Formula Q
  holderProof : P → Formula Q
  activeInSnapshot : P → Formula Q
  snapshotTime : P → Minutes Q
  maximumAge : P → Minutes Q
  expires : P → Minutes Q

def verifies {Q P} [Signature Q] (rules : Verification Q P) (p : P) : Formula Q :=
  under "AAF PR-1–3, PR-9, RV-2" define "presentation verifies in this view" as
    rules.directorySignature p AND rules.holderProof p AND rules.activeInSnapshot p AND
    Term.atLeast .clock (rules.snapshotTime p) AND
    .less .clock (.plus (rules.snapshotTime p) (rules.maximumAge p)) AND
    .less .clock (rules.expires p)

/-- Escrow only opens under the directory policy for this request. Retention
applies independently of the credential's current validity. -/
def mayIdentify {Q R} [Signature Q] (publishedProcess order retainedMapping : R → Formula Q)
    (r : R) : Formula Q :=
  under "AAF ES-1" define "directory may identify the principal for this request" as
    publishedProcess r AND order r AND retainedMapping r
end AAF
