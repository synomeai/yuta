import research.PublicRows
import research.GeneratedRows

namespace RowExchange
open YutaRun Meaning Direct Direct.Elim Tests.Direct PublicRows
open InductiveReview IndexedRows

-- One layer of observation. Carriers need not have the same layout.
structure Codec where
  nil : Value
  push : Value → Value → Value
  view : Value → Option (Option (Value × Value))
  base : view nil = some none
  step : ∀ x t, view (push x t) = some (some (x,t))

def scottView (v : Value) : Option (Option (Value × Value)) :=
  match unpack listD v with
  | .ok (j,[]) => if j.val = 0 then some none else none
  | .ok (j,[x,t]) => if j.val = 1 then some (some (x,t)) else none
  | _ => none

def scott : Codec where
  nil := node listD nilTag []
  push x t := node listD consTag [x,t]
  view := scottView
  base := rfl
  step := by intro x t; rfl

def pairs : Codec where
  nil := .pair .absent .absent
  push x t := .pair (.pair x .absent) t
  view
    | .pair .absent .absent => some none
    | .pair (.pair x .absent) t => some (some (x,t))
    | _ => none
  base := rfl
  step := by intro x t; rfl

def encode (c : Codec) := List.foldr c.push c.nil

def consume (c : Codec) (nil : B) (step : Value → B → B) : Nat → Value → Option B
  | 0,_ => none
  | k+1,v => do
    match ← c.view v with
    | none => return nil
    | some (x,t) => return step x (← consume c nil step k t)

theorem computes (c : Codec) (nil : B) (step : Value → B → B) (xs : List Value)
    {fuel : Nat} (h : xs.length < fuel) :
    consume c nil step fuel (encode c xs) = some (xs.foldr step nil) := by
  unfold encode
  induction xs generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ => simp [consume,c.base]
  | cons a xs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have p : xs.length < k := by simpa using h
      simp [consume,c.step,ih p]

def migrate (c d : Codec) := consume c d.nil d.push
theorem migration (c d : Codec) (xs : List Value) :
    migrate c d (xs.length+1) (encode c xs) = some (encode d xs) :=
  computes c _ _ xs (by omega)

theorem roundtrip (c d : Codec) (xs : List Value) :
    (migrate c d (xs.length+1) (encode c xs)).bind (migrate d c (xs.length+1)) =
      some (encode c xs) := by rw [migration]; exact migration d c xs

-- Clients receive the view, not the private codec. Fuel is a runtime
-- bound supplied by the caller, not a read from an erased index.
def Ready (c : Codec) := {p : Nat × Value // (consume c [] List.cons p.1 p.2).isSome}
def present (c : Codec) (xs : List Value) : Ready c :=
  ⟨(xs.length+1,encode c xs),by
    change (consume c [] List.cons (xs.length+1) (encode c xs)).isSome
    rw [computes _ _ _ _ (by omega)]; rfl⟩

def readBack (c : Codec) (p : Ready c) : List Value :=
  (consume c [] List.cons p.val.1 p.val.2).get p.property

theorem readPresent (c : Codec) (xs : List Value) : readBack c (present c xs) = xs := by
  apply Option.some.inj
  unfold readBack
  rw [Option.some_get]
  change consume c [] List.cons (xs.length+1) (encode c xs) = _
  rw [computes _ _ _ _ (by omega)]
  simp

def package (c : Codec) (a : API Value) :
    Package (⟨fun _ : Unit => a⟩ : Signature Unit Value) () where
  repr := Ready c
  put := present c
  read p := a.observe (readBack c p)
  law xs := congrArg a.observe (readPresent c xs)

theorem replace {B : Type} (a : API Value) (xs : List Value) (f : a.Obs → B) :
    f ((package scott a).read ((package scott a).put xs)) =
    f ((package pairs a).read ((package pairs a).put xs)) :=
  PublicRows.exchange (package scott a) (package pairs a) xs f

def pairCode : List Code → Code
  | [] => .pair .absent .absent
  | x::xs => .pair (.pair x .absent) (pairCode xs)

theorem pairRuns {g cs xs} (h : Arguments g cs xs) :
    Runs g (pairCode cs) (encode pairs xs) := by
  induction h with
  | nil => exact .pair .absent .absent
  | cons a _ _ ih => exact .pair (.pair a .absent) ih

variable {P : Value → Prop}
theorem canonical (xs : List Value) (valid : ∀ x ∈ xs, P x ∧ live x = true) :
    Built listD P (encode scott xs) := by
  induction xs with
  | nil => exact .make nilTag [] rfl (by simp) (by simp)
  | cons x xs ih =>
    refine .make consTag [x,encode scott xs] rfl ?_ ?_
    · intro v h
      change (Field.param,v) ∈ [(Field.param,x),(Field.child,encode scott xs)] at h
      simp at h
      exact h.symm ▸ valid x (by simp)
    · intro v h
      change (Field.child,v) ∈ [(Field.param,x),(Field.child,encode scott xs)] at h
      simp at h
      rw [h]
      exact ih (fun _ m => valid _ (.tail _ m))

-- The B2.5a consumer accepts the adapter output without reinterpreting
-- a pair as a selector closure.
theorem adapted {ds} {t : Task listD ds} (b : GeneratedRows.Generated t)
    (xs : List Value) (valid : ∀ x ∈ xs, P x ∧ live x = true) :
    ∃ v, migrate pairs scott (xs.length+1) (encode pairs xs) = some v ∧
      Built listD P v ∧ Eventually (fun n => run b.table n v) v := by
  have h := canonical xs valid
  obtain ⟨_,rfl,e⟩ := realizes (b.cert P).law h
  exact ⟨_,migration _ _ _,h,e⟩

example : unpack listD pairs.nil = .error "expected a constructor" := rfl
example : migrate pairs scott 1 (encode pairs [x]) = none := rfl
example : migrate pairs scott 2 (.pair .absent x) = none := rfl
example : migrate pairs scott 2 (encode pairs [.absent]) =
    some (encode scott [.absent]) := rfl
example : ¬ Built listD (fun _ => True) (encode scott [.absent]) := by
  intro h
  generalize e : encode scott [.absent] = v at h
  cases h with
  | make j xs len pay _ =>
    change node listD consTag [.absent,scott.nil] = _ at e
    obtain ⟨rfl,rfl⟩ := injective e
    have bad := (pay .absent (by
      change (Field.param,Value.absent) ∈ [(Field.param,.absent),(Field.child,scott.nil)]
      simp)).2
    contradiction

def headPos : Data listD consTag := ⟨⟨0,by decide⟩,rfl⟩
def sequenceAlg (P : Value → Prop) : Algebra listD (Payload P) (List Value) :=
  fun j a k => if h : j = consTag then
    (a (h.symm ▸ headPos)).val :: k (h.symm ▸ tailPos)
  else []

theorem bridge (t : Tree listD (Payload P)) :
    let xs := fold (sequenceAlg P) t
    xs.length = fold (lengthAlg _) t ∧
    encode scott xs = fold (vm listD P) t ∧
    ∀ x ∈ xs, P x ∧ live x = true := by
  induction t with
  | roll j a k ih =>
    match j with
    | ⟨0,_⟩ => exact ⟨rfl,rfl,by change ∀ x ∈ ([] : List Value), _; simp⟩
    | ⟨1,_⟩ =>
      have h := ih tailPos
      let vs := fold (sequenceAlg P) (k tailPos)
      let x := (a headPos).val
      change (x::vs).length = _ + 1 ∧
        node listD consTag [x,encode scott vs] =
          node listD consTag [x,fold (vm listD P) (k tailPos)] ∧
        ∀ v ∈ x::vs, P v ∧ live v = true
      refine ⟨congrArg Nat.succ h.1,?_,?_⟩
      · exact congrArg (fun v => node listD consTag [x,v]) h.2.1
      · intro v m
        rcases List.mem_cons.mp m with rfl|mem
        · exact (a headPos).property
        · exact h.2.2 v mem

theorem indexedExchange {n} (v : Fiber (lengthAlg (Payload P)) n) :
    let xs := fold (sequenceAlg P) v.val
    xs.length = n ∧
    migrate scott pairs (n+1) (fold (vm listD P) v.val) = some (encode pairs xs) ∧
    migrate pairs scott (n+1) (encode pairs xs) = some (fold (vm listD P) v.val) ∧
    Built listD P (encode scott xs) := by
  obtain ⟨t,rfl⟩ := v
  obtain ⟨len,repr,ok⟩ := bridge t
  dsimp only
  rw [← len, ← repr]
  exact ⟨rfl,migration _ _ _,migration _ _ _,canonical _ ok⟩

-- Execute the actual indexed constructor plan with a provider for the
-- abstract cons slot. The erased length and the erased type parameter
-- both occupy a single absent argument in this calling convention.
def consEnv (v tail : Value) :=
  [tail,v,.absent,maker listD consTag,.absent,.absent] ++ frame [natD]

theorem consRun {n} (v : Payload P) (tail : Fiber (lengthAlg (Payload P)) n) :
    let xs := fold (sequenceAlg P) tail.val
    ∃ c, emit IndexedRows.plan = some c ∧
      Runs (consEnv v.val (encode scott xs)) c (encode scott (v.val::xs)) ∧
      (v.val::xs).length = n+1 := by
  obtain ⟨len,_,ok⟩ := bridge tail.val
  have liveTail := (canonical _ ok).liveValue
  refine ⟨_,rfl,?_,congrArg Nat.succ (len.trans tail.property)⟩
  exact construct (d := listD) (j := consTag) (f := .slot 3) (cs := [.slot 1,.slot 0])
    (vs := [v.val,encode scott (fold (sequenceAlg P) tail.val)]) (.slot rfl rfl)
    (.cons (.slot rfl v.property.2) v.property.2
      (.cons (.slot rfl liveTail) liveTail .nil)) rfl

-- Untrusted input: the expected size is provided independently.
-- Success establishes validity of the rebuilt target, not provenance
-- or authorization of the source. No fallback to an empty list.
def checked (c : Codec) (P : Value → Prop) [DecidablePred P] (n : Nat) (v : Value) :
    Option {xs : List Value // xs.length = n ∧ Built listD P (encode scott xs)} := do
  let xs ← consume c [] List.cons (n+1) v
  if h : xs.length = n ∧ ∀ x ∈ xs, P x ∧ live x = true then
    return ⟨xs,h.1,canonical xs h.2⟩
  else none

#guard (checked pairs (fun _ => True) 2 (encode pairs [x,y])).isSome
#guard (checked pairs (fun _ => True) 1 (encode pairs [.absent])).isNone
#guard (checked pairs (fun _ => False) 1 (encode pairs [x])).isNone
#guard (checked pairs (fun _ => True) 2 (encode pairs [x])).isNone
#guard (checked pairs (fun _ => True) 1 (encode pairs [x,y])).isNone

end RowExchange
