import Law.Delaware.Chapter81.MemberRelations.Membership

namespace Delaware
open Legislation

/- § 81-401(a) “An AIC may have only 1 member.”
   These proofs concern the actual executable register, including partial evidence.
   They hold for every record book and query time. -/
private theorem bothTrue {a b : Option Bool} (h : Term.and3 a b = some true) :
    a = some true ∧ b = some true := by
  cases a with
  | none => cases b with | none => contradiction | some b => cases b <;> contradiction
  | some a =>
    cases a with
    | false => cases b with | none => contradiction | some b => cases b <;> contradiction
    | true => cases b with | none => contradiction | some b => cases b <;> simp_all [Term.and3]

private theorem fromComplete {b : Book} {v : Perspective} {pre state : Condition}
    (h : Established b v (.provided pre state)) : Established b v state := by
  unfold Established at *
  simp only [Term.eval] at h
  split at h
  · exact h
  · contradiction

private def Single (b : Book) (v : Perspective) (state : Person → Condition) :=
  ∀ p q, Established b v (state p) → Established b v (state q) → p = q

/- § 81-502(b) “the transferor ceases to be the member and the transferee becomes the member.”
   Both persons are queried against the same transfer decision. If the decision
   is unavailable, neither can use that decision as a grant. -/
private theorem singleChange {c} (b : Book) (v : Perspective) (state : Person → Condition)
    (one : Single b v state) (ev : Change c) : Single b v (applyChange state ev) := by
  intro p q hp hq
  cases ev with
  | cessation t holder =>
    exact one p q (bothTrue hp).1 (bothTrue hq).1
  | transfer t seller buyer x =>
    let guardExpr := atLeast Term.clock (number t.minute) AND
      Term.atTime t (state seller AND transferRequirements c seller buyer x)
    change (Term.ifElse guardExpr (.literal (decide (p = buyer))) (state p)).eval b v = some true at hp
    change (Term.ifElse guardExpr (.literal (decide (q = buyer))) (state q)).eval b v = some true at hq
    cases h : guardExpr.eval b v with
    | none => simp [Term.eval, h] at hp
    | some result =>
      cases result with
      | false =>
        simp [Term.eval, h] at hp hq
        exact one p q hp hq
      | true =>
        simp [Term.eval, h] at hp hq
        exact hp.trans hq.symm

private theorem foldSingle {c} (b : Book) (v : Perspective) (changes : List (Change c))
    (state : Person → Condition) (one : Single b v state) :
    Single b v (changes.foldl applyChange state) := by
  induction changes generalizing state with
  | nil => exact one
  | cons ev rest ih => exact ih _ (singleChange b v state one ev)

/- § 81-401(a) “An AIC may have only 1 member.”
   Two positive results from the enacted member definition identify the same person. -/
theorem soleMember {c} (r : Register c) (b : Book) (v : Perspective) (p q : Person)
    (hp : Established b v (member c r p)) (hq : Established b v (member c r q)) : p = q := by
  have unique : Single b v (replay r) := by
    apply foldSingle
    intro x y hx hy
    have ex := (bothTrue hx).1
    have ey := (bothTrue hy).1
    simp [Term.eval] at ex ey
    exact ex.trans ey.symm
  exact unique p q (fromComplete hp) (fromComplete hq)

/- § 81-401(b) “On filing ... identifying the person as the initial member; or ...
   As provided in §§ 81-502 or 81-503(d)”. Section 81-503(d) makes the completed
   sale operate as a transfer. Cessation cannot introduce a holder. -/
def recipients {c} : List (Change c) → List Person
  | [] => []
  | .transfer _ _ buyer _ :: tail => buyer :: recipients tail
  | .cessation .. :: tail => recipients tail

private theorem changeSource {c} (b : Book) (v : Perspective) (state : Person → Condition)
    (ev : Change c) (p : Person) (hp : Established b v (applyChange state ev p)) :
    Established b v (state p) ∨ p ∈ recipients [ev] := by
  cases ev with
  | cessation t h => exact Or.inl (bothTrue hp).1
  | transfer t seller buyer x =>
    let g := atLeast Term.clock (number t.minute) AND
      Term.atTime t (state seller AND transferRequirements c seller buyer x)
    change (Term.ifElse g (.literal (decide (p = buyer))) (state p)).eval b v = some true at hp
    cases e : g.eval b v with
    | none => simp [Term.eval, e] at hp
    | some value =>
      cases value with
      | false => exact Or.inl (by simpa [Established, Term.eval, e] using hp)
      | true =>
        right
        simpa [Term.eval, e, recipients] using hp

private theorem foldSource {c} (b : Book) (v : Perspective) (events : List (Change c))
    (state : Person → Condition) (p : Person) (hp : Established b v (events.foldl applyChange state p)) :
    Established b v (state p) ∨ p ∈ recipients events := by
  induction events generalizing state with
  | nil => exact Or.inl hp
  | cons ev rest ih =>
    rcases ih (applyChange state ev) hp with h | h
    · rcases changeSource b v state ev p h with old | introduced
      · exact Or.inl old
      · right
        cases ev <;> simp_all [recipients]
    · right
      cases ev <;> simp_all [recipients]

/- § 8005(b)(1) “Is an entity organized under the laws of this State.”
   § 8001(8)(c) “'Entity' does not include an individual.”
   An individual who actually holds the interest has a transfer in the record. -/
theorem individualAdmittedByTransfer {c} (r : Register c) (b : Book) (v : Perspective) (h : Human)
    (hm : Established b v (member c r (.individual h))) : Person.individual h ∈ recipients r.changes := by
  have live := fromComplete hm
  rcases foldSource b v r.changes _ (.individual h) live with impossible | transferred
  · have eq := (bothTrue impossible).1
    simp [Term.eval] at eq
  · exact transferred
end Delaware
