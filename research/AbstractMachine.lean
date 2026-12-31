import research.MachineObservation
import research.YutaRun.Code
import research.EnvironmentNormalization

namespace Yuta.Metatheory.Machine
open Yuta.Term Yuta.Observation
open YutaRun (Code Value eval)

-- Data-only instructions of YutaRun. A leaf is a structural delimiter.
-- No proofs, type representations, environments or source terms occur here.
inductive Data where
  | nil
  | fork (left right : Data)
  deriving Repr, DecidableEq

namespace Data

def code : Data → Code
  | nil => .absent
  | fork x y => .pair x.code y.code

def value : Data → Value
  | nil => .absent
  | fork x y => .pair x.value y.value

def depth : Data → Nat
  | nil => 1
  | fork x y => max x.depth y.depth + 1

theorem execute (p : Data) (env : List Value) {n} (h : p.depth ≤ n) :
    eval n env p.code = .ok p.value := by
  induction p generalizing n with
  | nil => cases n <;> simp [depth] at h; rfl
  | fork x y l r =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      simp only [depth,Nat.add_le_add_iff_right] at h
      simp only [code,eval,l (n := n) (by omega),r (n := n) (by omega)]; rfl

-- Self-contained metadata, using binary numbers so Unicode names and
-- unbounded constructor tags need no external dictionary or truncation.
def number (n : Nat) : Data :=
  if h : n = 0 then nil
  else fork (if n % 2 = 0 then nil else fork nil nil) (number (n/2))
termination_by n
decreasing_by omega

def spine : List Data → Data
  | [] => nil
  | x::xs => fork x (spine xs)

def label (key : String) (tag : Nat) :=
  fork (spine (key.toList.map (fun c => number c.toNat))) (number tag)

def node (key : String) (tag : Nat) (xs : List Data) :=
  fork (label key tag) (spine xs)

def pair (xs : List Data) := fork nil (spine xs)

end Data

def unnumber : Value → Option Nat
  | .absent => some 0
  | .pair .absent rest => return 2 * (← unnumber rest)
  | .pair (.pair .absent .absent) rest => return 2 * (← unnumber rest) + 1
  | _ => none

def unspine : Value → Option (List Value)
  | .absent => some []
  | .pair a b => return a :: (← unspine b)
  | _ => none

def name (x : Value) : Option String := do
  let cs ← (← unspine x).mapM fun c => return Char.ofNat (← unnumber c)
  return String.ofList cs

def read : Nat → Value → Option Yuta.Observation.View
  | 0,_ => none
  | k+1,.pair .absent fields => return .pair (← (← unspine fields).mapM (read k))
  | k+1,.pair (.pair key tag) fields =>
    return .node (← name key) (← unnumber tag) (← (← unspine fields).mapM (read k))
  | _,_ => none

theorem unnumber_number (n : Nat) : unnumber (Data.number n).value = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Data.number]
    split
    · subst n; rfl
    · have e := ih (n/2) (by omega)
      have h := Nat.div_add_mod n 2
      split
      · simp [Data.value,unnumber,e]
        omega
      · simp [Data.value,unnumber,e]
        omega

theorem unspine_spine (xs : List Data) :
    unspine (Data.spine xs).value = some (xs.map Data.value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Data.spine,Data.value,unspine,ih]; rfl

theorem name_ok (s : String) :
    name (Data.spine (s.toList.map (fun c => Data.number c.toNat))).value = some s := by
  simp [name,unspine_spine,List.mapM_map,Function.comp_def,unnumber_number]
  have same (xs : List Char) : xs.mapM (fun x => some x) = some xs := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.mapM_cons,ih]; rfl
  rw [same]; simp

theorem read_node (key tag xs k) :
    read (k+1) (Data.node key tag xs).value =
      ((xs.map Data.value).mapM (read k)).map (.node key tag) := by
  simp [Data.node,Data.label,Data.value,read,name_ok,unnumber_number,unspine_spine]
  cases xs.mapM (read k ∘ Data.value) <;> rfl

theorem read_pair (xs k) :
    read (k+1) (Data.pair xs).value =
      ((xs.map Data.value).mapM (read k)).map .pair := by
  simp [Data.pair,Data.value,read,unspine_spine]
  cases xs.mapM (read k ∘ Data.value) <;> rfl

-- All modes are read before code generation. A discarded field has no
-- instruction, even when it contains an arbitrarily large open term.
def emitNode (d : Env) (go : Expr → E Data) (key : String) (j : Nat)
    (xs : List Expr) : E Data := do
  let f ← family d key
  let some row := f.rows[j]? | throw "tag"
  unless row.fields.length == xs.length do throw "arity"
  return .node key j (← (Observation.args key row.fields xs).mapM go)

def emitPair (go : Expr → E Data) (s x y : Expr) : E Data := do
  let .sigma b c _ _ := s | throw "expected first-order data"
  return .pair (← (visible b x ++ visible c y).mapM go)

def residual (d : Env) : Nat → Expr → E Data
  | 0,_ => throw "projection budget"
  | k+1,.intro key j xs => emitNode d (residual d k) key j xs
  | k+1,.pack s x y => emitPair (residual d k) s x y
  | _,_ => throw "expected first-order data"

-- Closed specialization. Head computation takes place in the compiler.
-- A blocked head is normalized before compilation of its remaining data.
def lower (d : Env) : Nat → Nat → Expr → E Data
  | 0,_,_ => throw conversionExhausted
  | _+1,0,_ => throw "projection budget"
  | n+1,k+1,t => do
    if let some u := step t then return ← lower d n (k+1) u
    match t with
    | .intro key j xs => emitNode d (lower d n k) key j xs
    | .pack s x y => emitPair (lower d n k) (← computeAt n s) x y
    | _ => residual d (k+1) (← computeAt (n+1) t)

-- Relate successful observations to emitted programs via the VM decoder.
def Sim (k : Nat) (go : Expr → E Data) (observe : Expr → E Yuta.Observation.View) :=
  ∀ {t v}, observe t = .ok v → ∃ p, go t = .ok p ∧ read k p.value = some v

variable {k : Nat} {go : Expr → E Data} {out : Expr → E Yuta.Observation.View}

theorem simList (ih : Sim k go out) {xs ys} (h : List.mapM out xs = .ok ys) :
    ∃ ps, List.mapM go xs = .ok ps ∧ (ps.map Data.value).mapM (read k) = some ys := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨[],rfl,rfl⟩
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨_,a,_,b,rfl⟩ := h
    obtain ⟨p,e,f⟩ := ih a
    obtain ⟨ps,l,r⟩ := rec b
    refine ⟨p::ps,?_,?_⟩
    · rw [List.mapM_cons,e,l]; rfl
    · rw [List.map_cons,List.mapM_cons,f,r]; rfl

theorem simNode (ih : Sim k go out) {d key j xs v}
    (h : Observation.node d out key j xs = .ok v) :
    ∃ p, emitNode d go key j xs = .ok p ∧ read (k+1) p.value = some v := by
  unfold Observation.node at h
  unfold emitNode
  rw [bindOK] at h
  obtain ⟨f,l,h⟩ := h
  split at h
  · rename_i row tag
    split at h
    · simp only [bindOK,pureOK] at h
      obtain ⟨_,e,rfl⟩ := h
      obtain ⟨ps,a,b⟩ := simList ih e
      refine ⟨.node key j ps,bindOK.mpr ⟨_,l,?_⟩,?_⟩
      · simp only [tag,Observation.args]; split
        · rw [a]; rfl
        · contradiction
      · rw [read_node,b]; rfl
    · contradiction
  · contradiction

theorem simPair (ih : Sim k go out) {s x y v}
    (h : Observation.pair out s x y = .ok v) :
    ∃ p, emitPair go s x y = .ok p ∧ read (k+1) p.value = some v := by
  cases s <;> try contradiction
  case sigma b c _ _ =>
    simp only [Observation.pair,bindOK,pureOK] at h
    obtain ⟨_,e,rfl⟩ := h
    obtain ⟨ps,a,z⟩ := simList ih e
    refine ⟨.pair ps,?_,?_⟩
    · simp only [emitPair,a]; rfl
    · rw [read_pair,z]; rfl

theorem residualSim (d : Env) (k : Nat) : Sim k (residual d k) (payload d k) := by
  induction k with
  | zero => intro _ _ h; contradiction
  | succ k ih =>
    intro t v h
    cases t <;> try contradiction
    case intro => exact simNode ih h
    case pack s x y => cases s <;> try contradiction
                       exact simPair ih h

theorem lowerSim (d : Env) (n k : Nat) : Sim k (lower d n k) (Observation.early d n k) := by
  induction n generalizing k with
  | zero => intro _ _ h; contradiction
  | succ n ih =>
    intro t v h
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Observation.early.eq_def] at h
      rw [lower.eq_def]
      cases e : step t with
      | some u =>
        simp only [e] at h ⊢
        exact ih _ h
      | none =>
        simp only [e] at h ⊢
        cases t
        case intro => exact simNode (ih k) h
        case pack =>
          rw [bindOK] at h
          obtain ⟨s,w,z⟩ := h
          obtain ⟨p,l,r⟩ := simPair (ih k) z
          exact ⟨p,bindOK.mpr ⟨_,w,l⟩,r⟩
        all_goals
          rw [bindOK] at h
          obtain ⟨_,w,z⟩ := h
          obtain ⟨p,l,r⟩ := residualSim d _ z
          exact ⟨p,bindOK.mpr ⟨_,w,l⟩,r⟩

-- Keep the original typing and usage gate. The bound for eval is derived
-- from the actual instruction tree, independently of source normalization.
def compile (d : Env) (a t : Expr) (n : Nat) : E Data := do
  Request.check ⟨[],a⟩ d t
  residual d n (← computeAt n (expanded d t))

def run (p : Data) (k fuel : Nat) : E Yuta.Observation.View := do
  let x ← eval fuel [] p.code
  let some v := read k x | throw "invalid data image"
  return v

def execute (d : Env) (a t : Expr) (n : Nat) : E Yuta.Observation.View := do
  let p ← compile d a t n
  run p n p.depth

theorem checked {d a t n p} (h : compile d a t n = .ok p) :
    Request.check ⟨[],a⟩ d t = .ok () := by
  unfold compile at h
  rw [bindOK] at h
  obtain ⟨_,e,_⟩ := h
  exact e

-- The budget belongs to this particular execution, not its certificate.
private theorem replayRun {d a t n r} (ok : replay d a t n = .ok r) :
    computeAt n (expanded d t) = .ok r.term := by
  unfold replay at ok
  simp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · rename_i u e
    split at ok
    · split at ok
      · contradiction
      · cases ok; exact e
    · contradiction

private theorem evaluated {d q t n r} (ok : evaluate d q t n = .ok r) :
    computeAt n (expanded d t) = .ok r.term := by
  unfold evaluate at ok
  split at ok
  · split at ok
    · contradiction
    · simp only [bindOK,pureOK] at ok
      obtain ⟨r,h,rfl⟩ := ok
      exact replayRun h
  · contradiction

theorem compiled {d a t n v} (h : Yuta.Observation.observe d a t n = .ok v) :
    ∃ p, compile d a t n = .ok p ∧
      ∀ fuel ≥ p.depth, run p n fuel = .ok v := by
  unfold Yuta.Observation.observe at h
  rw [bindOK] at h
  obtain ⟨res,ev,proj⟩ := h
  obtain ⟨p,l,r⟩ := residualSim d n proj
  refine ⟨p,bindOK.mpr ⟨_,res.input,bindOK.mpr ⟨_,evaluated ev,l⟩⟩,?_⟩
  intro fuel e
  unfold run
  rw [bindOK]
  exact ⟨_,p.execute [] e,by rw [r]; rfl⟩

theorem observation {d a t n v} (h : Yuta.Observation.observe d a t n = .ok v) :
    execute d a t n = .ok v := by
  obtain ⟨p,l,r⟩ := compiled h
  exact bindOK.mpr ⟨_,l,r _ (Nat.le_refl _)⟩

#print axioms Data.execute
#print axioms checked
#print axioms compiled
#print axioms observation

end Yuta.Metatheory.Machine
