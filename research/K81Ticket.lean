import research.K81

namespace Research.K81.Ticket
open Yuta.K7 Yuta.K1 Yuta.Mixed K70.Borrow

-- F : Name -> Type, old and current names, opaque payload type, data,
-- erased witness F(current). Only the data occupies a runtime slot.
def names := Ctx.bind (.bind family .ghostReuse key) .ghostReuse key
def before := Ctx.bind (.bind names .ghostReuse (.univ 0)) .linear (.var 0)
def witness (i : Fin 5) : Term 5 := .app (.var 4) (.var i)
def ctx := Ctx.bind before .erased (witness 2)
def bundle (i : Fin 5) : Term 6 := .sigma .linear .erased (.var 2) (wk (wk (witness i)))
def send (i : Fin 5) : Term 6 := .pack (bundle i) (.var 1) (.var 0)

-- The checker derives the demand from the K7 argument, before erasure.
-- An untrusted report covers ALL slots, including type-only slots.
structure Arg where
  name : Nat
  term : Term 6
  report : Demand 6

def norm : View := fun x => reduce 20 x
def agreesWith (a b : Demand 6) := decide (∀ i c, (a i).get c = (b i).get c)
def inspect (n : Nat) (x : Arg) : Bool :=
  decide (x.name = n) && K80.testExit 20 ctx (bundle 2) x.term K80.nilD &&
  match scan norm ctx x.term with
  | some (d,_) => agreesWith d x.report
  | none => false

def Accepted (n : Nat) (x : Arg) :=
  x.name = n ∧ K80.Exit 20 ctx (bundle 2) x.term K80.nilD ∧
  ∃ p, scan norm ctx x.term = some (x.report,p)

theorem inspectExact (n : Nat) (x : Arg) : inspect n x = true ↔ Accepted n x := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,K80.testExact,Accepted]
  cases scan norm ctx x.term with
  | none => simp
  | some z =>
    obtain ⟨v,p⟩ := z
    simp only [agreesWith,decide_eq_true_eq,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨a,b,p,funext (fun i => Grade.ext (h i)),rfl⟩
    · rintro ⟨a,b,_,⟨rfl,_⟩⟩
      exact ⟨⟨a,b⟩,fun _ _ => rfl⟩

theorem measured (h : inspect n x = true) :
    Conv.Typed ctx x.term (bundle 2) ∧ OK (modes ctx) x.report := by
  obtain ⟨_,ok,p,e⟩ := (inspectExact ..).mp h
  refine ⟨K80.exitTyped ok,?_⟩
  obtain ⟨_,_,_,d,q,_,s,z,_⟩ := ok
  change scan norm ctx x.term = some (d,q) at s
  rw [e] at s
  cases s
  rwa [K80.leftId] at z

theorem noFalseZero (h : inspect n x = true) :
    (x.report 0).get 0 = 1 ∧ (x.report 0).get 1 = 0 ∧
    (x.report 1).get 0 = 1 ∧ (x.report 1).get 1 = 1 := by
  have ok := (measured h).2
  have exactAt (i : Fin 6) (c : Fin 2) (e : lo (modes ctx i) = hi (modes ctx i)) :
      (x.report i).get c = (hi (modes ctx i)).get c := by
    have low := ok.1 i c
    simp only [Function.comp_apply,e] at low
    have eq := Nat.le_antisymm (ok.2 i c) low
    simp only [Function.comp_apply] at eq
    generalize (x.report i).get c = a at *
    generalize (hi (modes ctx i)).get c = b at *
    cases a <;> cases b <;> first | rfl | contradiction
  exact ⟨exactAt 0 0 rfl,exactAt 0 1 rfl,exactAt 1 0 rfl,exactAt 1 1 rfl⟩

def actual : Demand 6 := fun i =>
  if i = 0 then hi .erased else if i = 1 then hi .linear else 0
def fresh (n : Nat) : Arg := ⟨n,send 2,actual⟩
theorem freshOK (n : Nat) : inspect n (fresh n) = true := by
  unfold inspect
  simp only [fresh,decide_true,Bool.true_and]
  rfl

def runArg (x : Arg) (address : Nat) := do
  let code ← compile 20 ctx x.term
  Yuta.K7.run 12 [.atom address] code

theorem erased (n address : Nat) :
    runArg (fresh n) address = some (.pair (some (.atom address)) none) := rfl
end Research.K81.Ticket

namespace Research.K81.Ticket
open K76
open OpenBoundary (Rule wpOf Answer Post)

inductive Public where
  | held (n : Nat)
  | spent
inductive Private where
  | boundary (i : Public)
  | pending (n : Nat)

def exit (n : Nat) (yes : Bool) : Public := if yes then .spent else .held (n+1)

inductive Ask : Public → Type where
  | submit (n ref : Nat) : Ask (.held n)
inductive Micro : Private → Type where
  | take (n : Nat) (arg : Arg) : Micro (.boundary (.held n))
  | settle (n : Nat) : Micro (.pending n)

def high : Interface Public where
  Cmd := Ask
  Reply _ := Bool
  next | .submit n _,r => exit n r
def low : Interface Private where
  Cmd := Micro
  Reply | .take .. => Unit | .settle .. => Bool
  next
    | .take n _,_ => .pending n
    | .settle n,r => .boundary (exit n r)

-- The lowerer may propose an untrusted argument. Only the matching
-- currently held reference can be used to construct a correct translation.
def translate (supply : Nat → Arg) : Impl high low Private.boundary := by
  intro i c
  change Ask i at c
  cases c with
  | submit n ref =>
    exact .ask (.take n (supply ref)) fun _ =>
      .ask (.settle n) fun r => .ret (.back (exit n r)
        (@Answer.done Public high (.held n) (.submit n ref) r))

theorem noEscape {V : Public → Type} (v : Out Private.boundary V (.pending n)) : False := by
  cases v

abbrev AState (_ : Public) := Unit
abbrev BState (_ : Private) := Unit
def d : Rule high AState
  | _,.submit n ref,_,k => ref = n ∧ ∀ r : Bool, k r ()
def e : Rule low BState
  | _,.take n x,_,k => inspect n x = true ∧ k () ()
  | _,.settle _,_,k => ∀ r : Bool, k r ()
def related : RelAt Private.boundary AState BState := fun _ _ _ => True

theorem opExact (supply : Nat → Arg) :
    Implements related d e (translate supply) ↔ ∀ n, inspect n (supply n) = true := by
  constructor
  · intro h n
    have yes := h (.held n) (.submit n n) () () trivial (fun _ _ => True)
      (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) ⟨rfl,fun _ => trivial⟩
    exact yes.1
  · intro valid i c s t _ P Q post pre
    change Ask i at c
    cases c with
    | submit n ref =>
      have eq : ref = n := pre.1
      exact ⟨by rw [eq]; exact valid n,fun r => post r () () trivial (pre.2 r)⟩

theorem verified : Implements related d e (translate fresh) := (opExact fresh).mpr freshOK

-- Check the low program also before selecting any concrete environment.
def audit {i : Private} {V : Private → Type} : Comp low V i → Bool
  | .ret _ => true
  | .ask (.take n x) k => inspect n x && audit (k ())
  | .ask (.settle _) k => audit (k false) && audit (k true)

theorem auditExact {V : Private → Type} (x : Comp low V i) :
    audit x = true ↔ wpOf e (fun _ _ _ => True) x () := by
  induction x with
  | ret => exact iff_of_true rfl trivial
  | ask c k ih =>
    change Micro _ at c
    cases c with
    | take n arg =>
      erw [audit,Bool.and_eq_true,ih ()]
      rfl
    | settle n =>
      erw [audit,Bool.and_eq_true,ih false,ih true]
      exact ⟨fun h b => by cases b; exact h.1; exact h.2, fun h => ⟨h false,h true⟩⟩

theorem link {V : Public → Type} (p : Comp high V i)
    (ok : wpOf d (fun _ _ _ => True) p ()) : audit (lower (translate fresh) p) = true :=
  (auditExact _).mpr (lift verified p _ _ (fun _ _ _ _ _ _ => trivial) trivial ok)
end Research.K81.Ticket

namespace Research.K81.Ticket
open K76
open OpenBoundary (wpOf)
variable {V : Public → Type}

-- Low execution evaluates the argument using the K7 VM. Checking all
-- branches is distinct from successful execution on one chosen path.
def addressOK (x : Arg) (a : Nat) :=
  match runArg x a with
  | some (.pair (some (.atom b)) none) => decide (b = a)
  | _ => false
theorem addressFresh (n a : Nat) : addressOK (fresh n) a = true := by
  unfold addressOK; rw [erased]; exact decide_eq_true rfl

abbrev Result (V : Public → Type) := Σ i, V i
def upper (V : Public → Type) (allow : Nat → Bool) :
    Handler high AState V Bool (Result V) where
  step := by
    intro i c _
    change Ask i at c
    cases c with
    | submit n ref => exact if ref = n then some ⟨allow n,allow n,()⟩ else none
  finish := fun {i} v _ => ⟨i,v⟩

def unpack {b} : Out Private.boundary V b → Result V
  | .back i v => ⟨i,v⟩
def machine (V : Public → Type) (allow : Nat → Bool) (address : Nat) :
    Handler low BState (Out Private.boundary V) (Option Bool) (Result V) where
  step := by
    intro i c _
    change Micro i at c
    cases c with
    | take n arg => exact if inspect n arg && addressOK arg address then some ⟨(),none,()⟩ else none
    | settle n => exact some ⟨allow n,some (allow n),()⟩
  finish := fun v _ => unpack v

def observe (z : List (Option Bool) × Result V) : List Bool × Result V :=
  (z.1.filterMap id,z.2)

-- Execution also needs evidence that the emitted payload reaches the
-- provider within the VM budget. Static usage does not imply this.
structure Realizes (supply : Nat → Arg) : Prop where
  operations : Implements related d e (translate supply)
  payload : ∀ n a, addressOK (supply n) a = true

theorem standard : Realizes fresh := ⟨verified,addressFresh⟩

theorem simulate {supply : Nat → Arg} (law : Realizes supply) (p : Comp high V i) (allow : Nat → Bool) (address : Nat)
    (ok : wpOf d (fun _ _ _ => True) p ()) :
    (K76.run (machine V allow address) (lower (translate supply) p) ()).map observe =
      K76.run (upper V allow) p () := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    change Ask _ at c
    cases c with
    | submit n ref =>
      have eq : ref = n := ok.1
      subst ref
      have tail := ih (allow n) (ok.2 (allow n))
      let h := machine V allow address
      let t := K76.run h (lower (translate supply) (k (allow n))) ()
      have take : h.step (Micro.take n (supply n)) () = some ⟨(),none,()⟩ := by
        change (if inspect n (supply n) && addressOK (supply n) address then
          some (⟨(),none,()⟩ : Σ _ : Unit, Option Bool × Unit) else none) = _
        rw [(opExact _).mp law.operations,law.payload]; rfl
      have up : (upper V allow).step (Ask.submit n n) () =
          some ⟨allow n,allow n,()⟩ := by
        change (if n = n then some (⟨allow n,allow n,()⟩ : Σ _ : Bool, Bool × Unit) else none) = _
        rw [ite_eq_left rfl]; rfl
      symm; erw [K76.run,up]; symm
      change (K76.run h (.ask (Micro.take n (supply n)) (fun _ =>
        .ask (Micro.settle n) fun r => lower (translate supply) (k r))) ()).map observe = _
      erw [K76.run,take]
      change ((t.map (prepend (some (allow n)))).map (prepend none)).map observe = _
      dsimp only
      erw [← tail]
      change _ = (t.map observe).map (prepend (allow n))
      cases t <;> rfl

-- A forged reference is rejected by the canonical translation, even
-- on a path that the currently installed environment never chooses.
theorem reflect (p : Comp high V i) :
    audit (lower (translate fresh) p) = true ↔ wpOf d (fun _ _ _ => True) p () := by
  refine ⟨?_,link p⟩
  induction p with
  | ret => exact fun _ => trivial
  | ask c k ih =>
    change Ask _ at c
    cases c with
    | submit n ref =>
      intro h
      change (inspect n (fresh ref) &&
        (audit (lower (translate fresh) (k false)) && audit (lower (translate fresh) (k true)))) = true at h
      simp only [Bool.and_eq_true] at h
      refine ⟨((inspectExact ..).mp h.1).1,fun r => ?_⟩
      change Bool at r
      cases r
      · exact ih false h.2.1
      · exact ih true h.2.2
end Research.K81.Ticket

namespace Research.K81.Ticket
open K76
open OpenBoundary (wpOf)
variable {V : Public → Type}

-- Rule out a vacuous none = none simulation at the execution boundary.
theorem upperTotal (p : Comp high V i) (allow : Nat → Bool)
    (ok : wpOf d (fun _ _ _ => True) p ()) :
    ∃ z, K76.run (upper V allow) p () = some z := by
  induction p with
  | ret => exact ⟨_,rfl⟩
  | ask c k ih =>
    change Ask _ at c
    cases c with
    | submit n ref =>
      have eq : ref = n := ok.1
      subst ref
      obtain ⟨z,tail⟩ := ih (allow n) (ok.2 (allow n))
      have up : (upper V allow).step (Ask.submit n n) () =
          some ⟨allow n,allow n,()⟩ := by
        change (if n = n then some (⟨allow n,allow n,()⟩ : Σ _ : Bool, Bool × Unit) else none) = _
        rw [ite_eq_left rfl]; rfl
      erw [K76.run,up]
      dsimp only
      erw [tail]
      exact ⟨_,rfl⟩

theorem endToEnd (p : Comp high V i) (allow : Nat → Bool) (address : Nat)
    (accept : audit (lower (translate fresh) p) = true) :
    ∃ z, K76.run (machine V allow address) (lower (translate fresh) p) () = some z ∧
      K76.run (upper V allow) p () = some (observe z) := by
  have ok := (reflect p).mp accept
  have e := simulate standard p allow address ok
  obtain ⟨z,h⟩ := upperTotal p allow ok
  rw [h] at e
  obtain ⟨r,er,e'⟩ := Option.map_eq_some_iff.mp e
  exact ⟨r,er,e' ▸ h⟩

-- Every transport through 'take' checks the former binder before settling;
-- the refused branch exposes only its successor name.
theorem stale (arg : Arg) (same : arg.name = n) :
    inspect (n+1) arg = false := by
  simp [inspect,same]

theorem consumed {V : Private → Type} (x : Arg)
    (k : Unit → Comp low V (.pending n))
    (ok : audit (.ask (Micro.take n x) k) = true) :
    x.name = n ∧ (x.report 0).get 0 = 1 ∧ (x.report 0).get 1 = 0 ∧
      (x.report 1).get 0 = 1 ∧ (x.report 1).get 1 = 1 := by
  erw [audit,Bool.and_eq_true] at ok
  exact ⟨((inspectExact ..).mp ok.1).1,noFalseZero ok.1⟩

end Research.K81.Ticket
