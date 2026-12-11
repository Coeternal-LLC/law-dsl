import Std
import Std.Time

/-! # A language for legislative definitions
The quotations in this module are examples from the proposed Delaware bill.
They motivate language primitives. The rules of the bill are declared in the
statute modules. All public evaluators below interpret the same syntax. -/
namespace Legislation

/- § 81-102(1) “as of any date of determination”; § 81-103(b) “at the time in question”.
Valid time and record time are independent. A view identifies the observer whose
record is being consulted. Time is measured in minutes on one common civil timeline. -/
structure Moment where
  minute : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

structure View (Observer : Type) where
  observer : Observer
  valid : Moment
  known : Moment
  deriving Repr

/- § 81-102(1)(d) “total assets exceeding the sum”; § 8002(f) “a majority”.
Quantities in different units cannot be added or compared. -/
inductive Measure | cents | count | days | months | minutes | percent
  deriving Repr, DecidableEq, BEq
inductive Ty | truth | quantity (unit : Measure) | text
  deriving Repr, DecidableEq
abbrev Ty.Value : Ty → Type
  | .truth => Bool
  | .quantity _ => Nat
  | .text => String

/- § 81-102(19) “the amount determined by the Secretary of State”.
A vocabulary declares its input questions and the only source competent to
answer each question. A derived concept lives in the expression language. -/
class CitationPolicy (Authority : Type) where
  requiresCitation : Authority → Bool
instance (priority := low) {A} : CitationPolicy A := ⟨fun _ => false⟩

/- § 81-103(a)(2) “or other law”; 29 Del. C. § 10002(o)(6) “specifically exempted
   from public disclosure by statute or common law”. An application invoking an
   outside authority must identify the issuing body and the provision or order. -/
structure ExternalSource where
  issuingBody : String
  provisionOrOrder : String
  namedBody : issuingBody.trimAscii.isEmpty = false
  namedSource : provisionOrOrder.trimAscii.isEmpty = false

/- § 81-103(a)(2) “under ... other law”. Validate externally supplied citations
   before attaching them to an application receipt. -/
def ExternalSource.identify (body locator : String) : Option ExternalSource :=
  if hb : body.trimAscii.isEmpty = false then
    if hl : locator.trimAscii.isEmpty = false then some ⟨body, locator, hb, hl⟩ else none
  else none

abbrev SourceBasis : Bool → Type
  | true => ExternalSource
  | false => Unit

def SourceBasis.describe : (required : Bool) → SourceBasis required → String
  | true, source => " · authority " ++ source.issuingBody ++ " · " ++ source.provisionOrOrder
  | false, _ => ""

class Signature (Q : Type) where
  Authority : Type
  sort : Q → Ty
  authority : Q → Authority
  citation : Q → String
  describe : Q → String
  attribution : Authority → String
  requiresCitation : Authority → Bool := fun _ => false

/- § 81-103(a) “Has actual knowledge of the fact”; § 81-116(d) “as to persons relying”.
A dated receipt belongs to *one question*, including all its arguments and its
issuer. The application authenticates evidence at this boundary. -/
structure Receipt {Q : Type} [s : Signature Q] (issuer : s.Authority) (q : Q) where
  authorized : s.authority q = issuer
  value : (s.sort q).Value
  reference : String
  recorded : Moment
  fromTime : Moment
  untilTime : Option Moment := none
  basis : SourceBasis (s.requiresCitation issuer)

structure RecordBook (Q Observer : Type) [s : Signature Q] where
  lookup : (view : View Observer) → (q : Q) → Option (Receipt (s.authority q) q)

def RecordBook.visible {Q O} [s : Signature Q] (book : RecordBook Q O)
    (v : View O) (q : Q) : Option (Receipt (s.authority q) q) := do
  let r ← book.lookup v q
  guard (r.recorded.minute ≤ v.known.minute && r.fromTime.minute ≤ v.valid.minute &&
    r.untilTime.all (fun t => v.valid.minute < t.minute))
  return r

/- § 81-102(1) “and”; § 81-401(b) “or”; § 81-407(a) “if ... not”.
A name preserves its authority and statutory wording in the syntax tree.
Holes have no input channel. Comparisons, arithmetic, and connectives are
interpreted here once for all statutes. -/
inductive Term (Q : Type) [s : Signature Q] : Ty → Type where
  | threshold (minimum : Nat) (electorate : List {q : Q // s.sort q = .truth}) : Term Q .truth
  | shiftMonths (date : Term Q (.quantity .minutes)) (months : Nat) : Term Q (.quantity .minutes)
  | nthScheduledDay (afterDate : Term Q (.quantity .minutes)) (scheduled : Term Q .truth)
      (ordinal horizon : Nat) : Term Q (.quantity .minutes)
  | civilYear (instant : Term Q (.quantity .minutes)) : Term Q (.quantity .count)
  | dayStart (instant : Term Q (.quantity .minutes)) : Term Q (.quantity .minutes)
  | provided {t} (evidence : Term Q .truth) (body : Term Q t) : Term Q t
  | clock : Term Q (.quantity .minutes)
  | literal {t} (x : t.Value) : Term Q t
  | read (q : Q) : Term Q (s.sort q)
  | gap {t} (cite reason : String) : Term Q t
  | named {t} (cite phrase : String) (body : Term Q t) : Term Q t
  | both (a b : Term Q .truth) : Term Q .truth
  | either (a b : Term Q .truth) : Term Q .truth
  | neg (p : Term Q .truth) : Term Q .truth
  | minus {u} (a b : Term Q (.quantity u)) : Term Q (.quantity u)
  | plus {u} (a b : Term Q (.quantity u)) : Term Q (.quantity u)
  | less {u} (a b : Term Q (.quantity u)) : Term Q .truth
  | equal {t} (a b : Term Q t) : Term Q .truth
  | ifElse {t} (cond : Term Q .truth) (yes no : Term Q t) : Term Q t
  | atRecordTime {t} (body : Term Q t) : Term Q t
  | asOf {t} (instant : Term Q (.quantity .minutes)) (body : Term Q t) : Term Q t
  | atTime {t} (when_ : Moment) (body : Term Q t) : Term Q t
  /- [new Proviso] Evidence chosen by a value read elsewhere: the question `family i`,
     where `i` is the value of `index` in the same view. Every member of the family
     has the same sort and the same issuer. -/
  | readAt {t} (index : Term Q (.quantity .minutes)) (family : Nat → Q) (issuer : s.Authority)
      (sorted : ∀ i, s.sort (family i) = t) (issued : ∀ i, s.authority (family i) = issuer) : Term Q t

abbrev Formula (Q : Type) [Signature Q] := Term Q .truth
namespace Term
variable {Q O : Type} [s : Signature Q]

/- § 81-102(1) “exceeding”; § 81-407(a) “would not be adequately capitalized”.
Missing evidence is inconclusive. A conclusive false conjunct or true
disjunct is decisive even when the other side is unknown. -/
def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, b => b
  | _, _ => none
def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, b => b
  | _, _ => none
def same : (t : Ty) → t.Value → t.Value → Bool
  | .truth, a, b => a == b
  | .quantity _, a, b => a == b
  | .text, a, b => a == b

/- 1 Del. C. § 302(13) “Month” means a calendar month, unless otherwise expressed.
   Signed dates before the Unix epoch are outside this draft's date domain.
   Standard-library month arithmetic clips to the last day of a shorter month. -/
def calendarShift (minute months : Nat) : Nat :=
  let day := Std.Time.PlainDate.ofEpochDay (.ofInt (minute / 1440 : Nat))
  let shifted := day.addMonthsClip (.ofInt months)
  shifted.toEpochDay.toInt.toNat * 1440 + minute % 1440

/- § 8006(a)(2) “within 10 business days of the filing”. Count subsequent civil
   days with a positive opening-calendar entry. One missing day can change the
   ordinal, so stop at the first unknown. The search bound limits computation.
   Exhaustion produces no date. Minute 1439 is the inclusive end of the due day. -/
private def nthScheduled (onDay : Nat → Option Bool) (first : Nat) (ordinal : Nat) :
    Nat → Option Nat
  | 0 => none
  | fuel + 1 => do
    let open_ ← onDay first
    if open_ && ordinal == 1 then return first + 1439
    if ordinal == 0 then none
    else nthScheduled onDay (first + 1440) (if open_ then ordinal - 1 else ordinal) fuel

def eval (book : RecordBook Q O) (v : View O) : {t : Ty} → Term Q t → Option t.Value
  | _, .threshold minimum electorate =>
    let votes := electorate.map (fun key =>
      (book.visible v key.val).map (fun r => (cast (congrArg Ty.Value key.property) r.value : Bool)))
    let yes := votes.count (some true)
    if yes ≥ minimum then some true
    else if yes + votes.count none < minimum then some false else none
  | _, .shiftMonths d n => return calendarShift (← eval book v d) n
  | _, .nthScheduledDay d scheduled n fuel => do
    let start ← eval book v d
    nthScheduled (fun m => eval book {v with valid := ⟨m⟩} scheduled)
      ((start / 1440 + 1) * 1440) n fuel
  | _, .civilYear d => return (Std.Time.PlainDate.ofEpochDay (.ofInt ((← eval book v d) / 1440 : Nat))).year.toInt.toNat
  | _, .dayStart d => return ((← eval book v d) / 1440) * 1440
  | _, .provided premise body => if eval book v premise == some true then eval book v body else none
  | _, .clock => some v.valid.minute
  | _, .literal x => some x
  | _, .read q => (book.visible v q).map (·.value)
  | _, .gap .. => none
  | _, .named _ _ body => eval book v body
  | _, .both a b => and3 (eval book v a) (eval book v b)
  | _, .either a b => or3 (eval book v a) (eval book v b)
  | _, .neg p => (eval book v p).map (!·)
  | _, .minus a b => return (← eval book v a) - (← eval book v b)
  | _, .plus a b => return (← eval book v a) + (← eval book v b)
  | _, .less a b => return decide ((← eval book v a) < (← eval book v b))
  | _, .equal (t := t) a b => return same t (← eval book v a) (← eval book v b)
  | _, .ifElse p a b => do if ← eval book v p then eval book v a else eval book v b
  | _, .atRecordTime p => eval book {v with valid := v.known} p
  | _, .asOf instant p => do eval book {v with valid := ⟨← eval book v instant⟩} p
  | _, .atTime time p => eval book {v with valid := time} p
  | _, .readAt index family _ sorted _ => do
    let i ← eval book v index
    (book.visible v (family i)).map (fun r => cast (congrArg Ty.Value (sorted i)) r.value)

/- § 8005(b) “all of the following”; § 8009(e)(1) “any of the following”.
Finite quantifiers take the statutory domain as their input. -/
def all (ps : List (Formula Q)) : Formula Q := ps.foldr .both (.literal true)
def any (ps : List (Formula Q)) : Formula Q := ps.foldr .either (.literal false)
def atLeast {u} (actual minimum : Term Q (.quantity u)) : Formula Q := .neg (.less actual minimum)
def number {u} (n : Nat) : Term Q (.quantity u) := .literal n

/- § 8001(1) “means as defined under § 81-102”. A meaning query traverses
the actual body, including the input terms inside numeric expressions. -/
def display : (t : Ty) → t.Value → String
  | .truth, v => toString v
  | .quantity u, v => s!"{v} {reprStr u}"
  | .text, v => v

def walk {Context : Type} (leaf : Context → Q → String)
    (atDate : Context → Moment → Context) (atValue : Context → Term Q (.quantity .minutes) → Context)
    (knownView : Context → Context) (ctx : Context) (depth : Nat) : {t : Ty} → Term Q t → List String
  | t, e =>
    let pad := String.ofList (List.replicate (depth * 2) ' ')
    let line := fun (msg : String) => [pad ++ msg]
    match e with
    | .threshold minimum electorate =>
      line s!"at least {minimum} of {electorate.length}" ++ electorate.map (fun k =>
        pad ++ "  " ++ s.citation k.val ++ " · " ++ s.describe k.val ++ " [" ++
          s.attribution (s.authority k.val) ++ "]" ++ leaf ctx k.val)
    | .shiftMonths d n => line s!"add {n} calendar months" ++ walk leaf atDate atValue knownView ctx (depth+1) d
    | .nthScheduledDay d openDay n horizon =>
      let dates := (List.range horizon).flatMap fun i =>
        let atDay := Term.plus (.dayStart d) (Term.number ((i + 1) * 1440))
        [pad ++ s!"  day +{i + 1}"] ++
          walk leaf atDate atValue knownView (atValue ctx atDay) (depth + 2) openDay
      line s!"end of scheduled day {n} after filing (evidence search up to {horizon} days)" ++
        walk leaf atDate atValue knownView ctx (depth+1) d ++ dates
    | .civilYear d => line "calendar year" ++ walk leaf atDate atValue knownView ctx (depth+1) d
    | .dayStart d => line "civil day starts" ++ walk leaf atDate atValue knownView ctx (depth+1) d
    | .provided premise body => line "requires a sufficient evidentiary record" ++ walk leaf atDate atValue knownView ctx (depth+1) premise ++ walk leaf atDate atValue knownView ctx (depth+1) body
    | .clock => line "valid time of the query"
    | .literal v => line ("literal " ++ display t v)
    | .read q => line (s.citation q ++ " · " ++ s.describe q ++ " [" ++ s.attribution (s.authority q) ++ "]" ++ leaf ctx q)
    | .gap c why => line (c ++ " · OPEN · " ++ why)
    | .named c phrase b => line (c ++ " · " ++ phrase) ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .both a b => line "both" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .either a b => line "either" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .neg a => line "negation" ++ walk leaf atDate atValue knownView ctx (depth+1) a
    | .minus a b => line "nonnegative difference" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .plus a b => line "sum" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .less a b => line "less than" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .equal a b => line "equal" ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .ifElse c a b => line "if / then / else" ++ walk leaf atDate atValue knownView ctx (depth+1) c ++ walk leaf atDate atValue knownView ctx (depth+1) a ++ walk leaf atDate atValue knownView ctx (depth+1) b
    | .atRecordTime a => line "valid as of record time" ++ walk leaf atDate atValue knownView (knownView ctx) (depth+1) a
    | .asOf instant a => line "as of" ++ walk leaf atDate atValue knownView ctx (depth+1) instant ++ walk leaf atDate atValue knownView (atValue ctx instant) (depth+1) a
    | .atTime m a => line s!"at minute {m.minute}" ++ walk leaf atDate atValue knownView (atDate ctx m) (depth+1) a
    | .readAt index _ issuer _ _ => line ("evidence chosen by the value below [" ++ s.attribution issuer ++ "]") ++
        walk leaf atDate atValue knownView ctx (depth+1) index

def meaning {t} (e : Term Q t) := String.intercalate "\n" (e.walk (fun (_ : Unit) _ => "") (fun c _ => c) (fun c _ => c) id () 0)
/- § 81-103(b) “from all the facts known to the person at the time in question”.
   The same syntax walker can report the receipt actually visible at each time. -/
def explain {t} (e : Term Q t) (book : RecordBook Q O) (v : View O) : String :=
  let leaf := fun (ctx : Option (View O)) (q : Q) =>
    match ctx.bind (fun view => book.visible view q) with
    | none => " · unknown"
    | some r => " · " ++ display (s.sort q) r.value ++ " · " ++ r.reference ++
      SourceBasis.describe (s.requiresCitation (s.authority q)) r.basis
  let atDate := fun (ctx : Option (View O)) (m : Moment) => ctx.map (fun view => { view with valid := m })
  let atValue := fun (ctx : Option (View O)) (t : Term Q (.quantity .minutes)) => do
    let view ← ctx
    let atMinute ← t.eval book view
    return {view with valid := ⟨atMinute⟩}
  String.intercalate "\n" (e.walk leaf atDate atValue (fun ctx => ctx.map (fun w => {w with valid := w.known})) (some v) 0)
end Term

/- § 81-405 “The member owes the AIC fiduciary duties of loyalty and care.”
The parties and the action are values of the enacted vocabulary. A rule pairs
a condition with its consequence. Establishing its application requires a
kernel-checkable derivation for that very book, view, and rule. -/
/- `unable`: the act is beyond the actor's power (“only X has power to …”, said of everyone else). -/
inductive Force | must | may | mustNot | countsAs | liable | empowered | unable
  deriving Repr, DecidableEq
/- § 8007(a)(2) “within 24 months”; § 81-402(b) “keep the AIC adequately capitalized”.
   A declared deadline or interval is a legislative value expression and has
   the same interpretation and provenance as the condition which creates a duty. -/
inductive Schedule (Q : Type) [Signature Q] where
  | unspecified
  | byTime (deadline : Term Q (.quantity .minutes))
  | throughout (start finish : Term Q (.quantity .minutes))
  | atTime (moment : Term Q (.quantity .minutes))

structure Rule (Q Action : Type) [Signature Q] where
  citation : String
  condition : Formula Q
  force : Force
  consequence : Action
  schedule : Schedule Q := .unspecified
  amount : Option (Term Q (.quantity .cents)) := none

def Established {Q O} [Signature Q] (b : RecordBook Q O) (v : View O)
    (p : Formula Q) : Prop := p.eval b v = some true

def Rule.apply? {Q O A} [Signature Q] (r : Rule Q A) (b : RecordBook Q O) (v : View O) :
    Option { outcome : Force × A // outcome = (r.force, r.consequence) ∧ Established b v r.condition } :=
  if h : r.condition.eval b v = some true then some ⟨_, rfl, h⟩ else none

/- § 81-407(a) “Notwithstanding § 81-406”. A priority exception is part of
the lower rule's effective condition. An unresolved exception blocks issuance. -/
def Rule.exceptWhen {Q A} [Signature Q] (r : Rule Q A) (cite : String) (p : Formula Q) : Rule Q A :=
  { r with condition := .both r.condition (.neg (.named cite "overriding exception" p)) }

scoped infixr:35 " AND " => Term.both
scoped infixr:30 " OR " => Term.either
scoped prefix:60 "NOT " => Term.neg
scoped syntax "under " str " define " str " as " term : term
scoped macro_rules
  | `(under $c:str define $n:str as $body:term) => `(Term.named $c $n $body)
/- § 81-405 “The member owes the AIC fiduciary duties of loyalty and care.” -/
scoped syntax "provision " str " when " term " yields " term " forAct " term : term
scoped macro_rules
  | `(provision $c:str when $p:term yields $f:term forAct $a:term) => `(Rule.mk $c $p $f $a .unspecified none)
end Legislation
