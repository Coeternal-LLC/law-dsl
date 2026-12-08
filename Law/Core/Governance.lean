import Law.Core.Language

namespace Legislation
/- § 8002(a)(1) “or a designee appointed by a member serving by virtue of position”;
   § 8002(d) “has the same duties and rights as the member”.
   Each grant has a holder, permitted acts, permitted purposes, lifetime and
   remaining delegation depth. A declaration of authority supplies the roots. -/
structure Grant (Party Act Purpose : Type) where
  holder : Party
  acts : List Act
  purposes : List Purpose
  begins : Moment
  ends : Moment
  depth : Nat
  deriving Repr

def Narrower {P A U} (parent child : Grant P A U) : Prop :=
  (∀ a ∈ child.acts, a ∈ parent.acts) ∧ (∀ u ∈ child.purposes, u ∈ parent.purposes) ∧
  parent.begins.minute ≤ child.begins.minute ∧ child.ends.minute ≤ parent.ends.minute

/- § 8002(c) “serve at the pleasure of the Governor or Secretary of State, as applicable”.
   Each delegation carries the grantor's handle. Exercising a derived power
   checks the live chain so revocation also disables downstream authority. -/
structure GrantHandle (P : Type) where
  grantor : P
  serial : Nat
  deriving Repr, DecidableEq

inductive Power {P A U : Type} (root : Grant P A U → Prop)
    (recognition : Grant P A U → Grant P A U → Prop)
    (authorizedDelegation : Grant P A U → Grant P A U → GrantHandle P → Prop) : Grant P A U → Type where
  | rootGrant {g} (enacted : root g) : Power root recognition authorizedDelegation g
  | delegate {g d} (parent : Power root recognition authorizedDelegation g) (handle : GrantHandle P)
      (byHolder : handle.grantor = g.holder) (consent : authorizedDelegation g d handle) (within : Narrower g d)
      (depth : d.depth < g.depth) : Power root recognition authorizedDelegation d
  | countsAs {g d} (parent : Power root recognition authorizedDelegation g) (declared : recognition g d)
      (within : Narrower g d) (noAddedDelegability : d.depth ≤ g.depth) : Power root recognition authorizedDelegation d

theorem Power.hasRoot {P A U} {root rec auth : _} {g : Grant P A U}
    (p : Power root rec auth g) : ∃ origin, root origin := by
  induction p with
  | rootGrant enacted => exact ⟨_, enacted⟩
  | delegate _ _ _ _ _ _ ih => exact ih
  | countsAs _ _ _ _ ih => exact ih

def Power.live {P A U} {root rec auth : _} {g : Grant P A U} (now : Moment)
    (revoked : GrantHandle P → Bool) (p : Power root rec auth g) : Bool :=
  g.begins.minute ≤ now.minute && now.minute ≤ g.ends.minute &&
    match p with
    | .rootGrant _ => true
    | .delegate parent handle .. => !revoked handle && parent.live now revoked
    | .countsAs parent .. => parent.live now revoked

/- § 8009(b) “must immediately cease offering an innovation”;
   § 8009(c) “continue to fulfill those duties or arrange for another person to fulfill those duties”.
   A workflow is indexed by its open duties. Closing a case requires an empty
   list. A violation consumes the old duty and adds its declared reparation. -/
inductive DutyKind | achievement (byTime : Moment) | maintenance (fromTime untilTime : Moment) | punctual (atTime : Moment)
  deriving Repr, DecidableEq
inductive Resolution | discharged | waived | released
  deriving Repr, DecidableEq

inductive Workflow {Duty : Type} (created : Duty → Prop) (finish : Duty → Resolution → Prop)
    (reparation : Duty → List Duty → Prop) : List Duty → List Duty → Type where
  | unchanged (duties : List Duty) : Workflow created finish reparation duties duties
  | incur {before after} (steps : Workflow created finish reparation before after)
      (d) (rule : created d) : Workflow created finish reparation before (d :: after)
  | settle {before left right d} (steps : Workflow created finish reparation before (left ++ d :: right))
      (how) (certificate : finish d how) : Workflow created finish reparation before (left ++ right)
  | breach {before left right d} (steps : Workflow created finish reparation before (left ++ d :: right))
      (owed) (rule : reparation d owed) : Workflow created finish reparation before (left ++ owed ++ right)

structure ClosedCase {D : Type} (created : D → Prop) (finish : D → Resolution → Prop)
    (repair : D → List D → Prop) (opening : List D) where
  history : Workflow created finish repair opening []

/- § 81-407(a) “Notwithstanding § 81-406”; § 81-205(b) “If the operating agreement does not
   address a matter, this chapter governs the matter.” A docket considers conflicting stances
   about one action and relationship. Statute-specific bodies are ordinary legislative terms.
   A defeater can oppose a conclusion but cannot establish one. -/
inductive Strength | strict | defeasible | defeater deriving DecidableEq, Repr
inductive Direction | allow | forbid deriving DecidableEq, Repr
structure Candidate (Q : Type) [Signature Q] where
  citation : String
  stance : Direction
  strength : Strength
  guard : Formula Q

structure Priority where
  higher : String
  lower : String
  deriving DecidableEq, Repr

inductive Decision | determined (direction : Direction) | unresolved | conflict | inapplicable
  | invalidDraft (why : String)
  deriving DecidableEq, Repr

def outranks (order : List Priority) (higher lower : String) : Bool :=
  let rec reach (fuel : Nat) (frontier : List String) :=
    match fuel with
    | 0 => false
    | n+1 =>
      let next := (order.filter (fun edge => frontier.contains edge.higher)).map (·.lower)
      next.contains lower || reach n next
  reach order.length [higher]

def resolve {Q O} [Signature Q] (b : RecordBook Q O) (v : View O)
    (clauses : List (Candidate Q)) (order : List Priority) : Decision := Id.run do
  let ids := clauses.map (·.citation)
  if !decide ids.Nodup then return .invalidDraft "duplicate provision identifier"
  if order.any (fun edge => !ids.contains edge.higher || !ids.contains edge.lower) then
    return .invalidDraft "unresolved priority reference"
  if ids.any (fun key => outranks order key key) then return .invalidDraft "cyclic priority"
  let certain := clauses.filter (fun r => r.guard.eval b v == some true)
  let possible := clauses.filter (fun r => r.guard.eval b v != some false)
  let dominates := fun (x y : Candidate Q) =>
    (x.strength == .strict && y.strength != .strict) ||
    (y.strength != .strict && outranks order x.citation y.citation)
  let undefeated := fun (pool : List (Candidate Q)) (r : Candidate Q) =>
    !(pool.any (fun other => other.stance != r.stance &&
      !(certain.any (fun ally => ally.stance == r.stance && dominates ally other))))
  let supports := fun (pool : List (Candidate Q)) (side : Direction) =>
    pool.any (fun r => r.stance == side && r.strength != .defeater)
  let wins := fun side => certain.any (fun r => r.stance == side && r.strength != .defeater && undefeated possible r)
  if wins .allow then return .determined .allow
  if wins .forbid then return .determined .forbid
  let unopposedByPriority := certain.filter (fun r =>
    !certain.any (fun other => other.stance != r.stance && dominates other r))
  if supports unopposedByPriority .allow && supports unopposedByPriority .forbid then
    return .conflict
  if supports possible .allow || supports possible .forbid then return .unresolved
  return .inapplicable
end Legislation

namespace Legislation
/- § 8009(c) “must continue to fulfill those duties or arrange for another person
   to fulfill those duties”. Every removed item has a settlement or breach step
   in the same workflow. Breach steps introduce exactly the declared reparations. -/
def Workflow.accounted {D} {C F R} {before after : List D}
    (w : Workflow C F R before after) : List D :=
  match w with
  | .unchanged _ => []
  | .incur prior .. => prior.accounted
  | .settle (d := d) prior .. => d :: prior.accounted
  | .breach (d := d) prior .. => d :: prior.accounted

theorem Workflow.noSilentDrop {D} {C F R} {before after : List D}
    (w : Workflow C F R before after) {d : D} (present : d ∈ before) :
    d ∈ after ∨ d ∈ w.accounted := by
  induction w with
  | unchanged => exact Or.inl present
  | incur prior item rule ih =>
    rcases ih with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h
  | settle prior how cert ih =>
    rcases ih with h | h
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with left | identical | right
      · exact Or.inl (List.mem_append_left _ left)
      · exact Or.inr (by simp [Workflow.accounted, identical])
      · exact Or.inl (List.mem_append_right _ right)
    · exact Or.inr (List.mem_cons_of_mem _ h)
  | breach prior owed rule ih =>
    rcases ih with h | h
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with left | identical | right
      · exact Or.inl (by simp only [List.mem_append]; exact Or.inl (Or.inl left))
      · exact Or.inr (by simp [Workflow.accounted, identical])
      · exact Or.inl (by simp only [List.mem_append]; exact Or.inr right)
    · exact Or.inr (List.mem_cons_of_mem _ h)
end Legislation
