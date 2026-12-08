import Law.Core.Language

namespace Legislation
/- § 8007(a)(2) “Complete the test ... within 24 months”; draft § 5 “expires
36 months after this Act’s enactment into law”. A temporal invariant can relate
dates computed by different provisions. Each state has its own record and
perspective. Edges describe the events admitted by a particular finite model. -/
structure FiniteModel (State Q Observer : Type) [Signature Q] where
  states : List State
  initial : List State
  next : State → List State
  book : State → RecordBook Q Observer
  view : State → View Observer

inductive InvariantResult (State : Type) where
  | holds
  | counterexample (path : List State)
  | missingEvidence (path : List State)
  | invalidModel (reason : String)
  deriving Repr, DecidableEq

/- § 8003(b) “The regulatory sandbox exists until ...”; § 8007(a)(2) “within
24 months”. Explore all reachable states in the declared model. Each round
adds successors of the last frontier. Recording a single path per state is
sufficient for a state invariant. A known counterexample takes precedence
over an inconclusive observation elsewhere. -/
def checkInvariant {S Q O} [DecidableEq S] [Signature Q] (model : FiniteModel S Q O)
    (property : S → Formula Q) : InvariantResult S := Id.run do
  let domain := model.states.eraseDups
  if model.initial.isEmpty then return .invalidModel "no initial state"
  if !(model.initial.all domain.contains) then return .invalidModel "initial state outside domain"
  if !(domain.all fun state => (model.next state).all domain.contains) then
    return .invalidModel "transition outside domain"
  let mut seen := model.initial.eraseDups
  let mut frontier := seen.map fun s => (s, [s])
  let mut missing := none
  for _ in [:domain.length] do
    let mut following := []
    for (s, path) in frontier do
      match (property s).eval (model.book s) (model.view s) with
      | some false => return .counterexample path.reverse
      | none => if missing.isNone then missing := some path.reverse
      | some true => pure ()
      for t in model.next s do
        if !seen.contains t then
          seen := t :: seen
          following := (t, t :: path) :: following
    frontier := following.reverse
    if frontier.isEmpty then break
  match missing with
  | some path => return .missingEvidence path
  | none => return .holds
end Legislation
