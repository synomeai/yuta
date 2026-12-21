import K96
import research.IS1

namespace Yuta.K97
open Research.K76 K96

-- Outer none = no authority for this page. Missing keys are inside Page.
abbrev Heap (I S : Type) := I → Option S
variable {I S : Type}

def Apart (a b : Heap I S) := ∀ i, a i = none ∨ b i = none
def union (a b : Heap I S) : Heap I S := fun i => (a i).or (b i)
def Join (a b c : Heap I S) := Apart a b ∧ c = union a b

theorem unit (a : Heap I S) : Join (fun _ => none) a a :=
  ⟨fun _ => .inl rfl,rfl⟩

theorem comm {a b c : Heap I S} (h : Join a b c) : Join b a c := by
  refine ⟨fun i => (h.1 i).symm,?_⟩
  rw [h.2]
  funext i
  rcases h.1 i with u|u <;> simp [union,u]

theorem regroup {a b c d e : Heap I S} (h : Join a b d) (g : Join d c e) :
    Join b c (union b c) ∧ Join a (union b c) e := by
  obtain ⟨ab,rfl⟩ := h
  obtain ⟨dc,rfl⟩ := g
  refine ⟨⟨?_,rfl⟩,?_,?_⟩
  · intro i
    specialize dc i
    cases x : a i <;> simp [union,x] at dc <;> first | exact dc | exact .inr dc
  · intro i
    specialize dc i
    specialize ab i
    cases x : a i <;> simp [union,x] at ab dc ⊢
    exact ⟨ab,dc⟩
  · funext i; cases x : a i <;> simp [union,x]

abbrev Assertion (I S : Type) := Heap I S → Prop
def star (P F : Assertion I S) : Assertion I S :=
  fun h => ∃ a b, Join a b h ∧ P a ∧ F b

abbrev Command (I : Type) := I × Request
abbrev Event (I : Type) := Command I × Outcome
def api (I : Type) : Interface Unit where
  Cmd _ := Command I
  Reply _ := Outcome
  next _ _ := ()

abbrev Client (I A : Type) := Comp (api I) (fun _ => A) ()
abbrev Device (S : Type) := S → Request → Option (Outcome × S)

variable [DecidableEq I] {A : Type}

def writeAt (h : Heap I S) (i : I) (x : S) : Heap I S :=
  fun j => if j = i then some x else h j

-- The handler has no access to the rest of the heap. A refusal is a
-- normal reply. Missing authority or a broken ABI stops the interpreter.
def act (d : Device S) (h : Heap I S) (c : Command I) : Option (Outcome × Heap I S) := do
  let x ← h c.1
  let (r,y) ← d x c.2
  return (r,writeAt h c.1 y)

theorem frameStep {d : Device S} {h f t : Heap I S} {c r}
    (ok : act d h c = some (r,t)) (sep : Apart h f) :
    act d (union h f) c = some (r,union t f) ∧ Apart t f := by
  cases e : h c.1 with
  | none => simp [act,e] at ok
  | some s =>
    cases k : d s c.2 with
    | none => simp [act,e,k] at ok
    | some z =>
      obtain ⟨u,v⟩ := z
      simp [act,e,k] at ok
      obtain ⟨rfl,rfl⟩ := ok
      constructor
      · have eq : writeAt (union h f) c.1 v = union (writeAt h c.1 v) f := by
          funext i; by_cases p : i = c.1 <;> simp [writeAt,union,p]
        have read : union h f c.1 = some s := by simp [union,e]
        simp [act,read,k,eq]
      · intro i
        by_cases p : i = c.1
        · subst i; exact .inr ((sep _).resolve_left (by simp [e]))
        · simpa [writeAt,p] using sep i

abbrev Machine (I S : Type) := S → Command I → Option (Outcome × S)

def interpret (m : Machine I S) : Handler (api I) (fun _ => S) (fun _ => A)
    (Event I) (A × S) where
  step c s := (m s c).map fun (r,t) => ⟨r,(c,r),t⟩
  finish a s := (a,s)

def eval (m : Machine I S) (p : Client I A) (s : S) := run (interpret m) p s

omit [DecidableEq I] in
theorem askEval (m : Machine I S) (c : Command I) (k : Outcome → Client I A) (s : S) :
    eval m (.ask c k) s = (m s c).bind fun (r,t) => (eval m (k r) t).map (prepend (c,r)) := by
  unfold eval
  refine (run.eq_2 (interpret m) s c k).trans ?_
  simp only [interpret]
  cases m s c with
  | none => rfl
  | some z => cases z; rfl

def handler (d : Device S) : Handler (api I) (fun _ => Heap I S) (fun _ => A)
    (Event I) (A × Heap I S) := interpret (act d)

def exec (d : Device S) (p : Client I A) (h : Heap I S) := eval (act d) p h

theorem execAsk (d : Device S) (c : Command I) (k : Outcome → Client I A) (h : Heap I S) :
    exec d (.ask c k) h =
      match act d h c with
      | none => none
      | some (r,t) => (exec d (k r) t).map (prepend (c,r)) := by
  refine (askEval (act d) c k h).trans ?_
  cases act d h c with
  | none => rfl
  | some z => cases z; rfl

omit [DecidableEq I] in
theorem clientInd {motive : Client I A → Prop}
    (ret : ∀ x, motive (.ret x))
    (ask : ∀ (c : Command I) (k : Outcome → Client I A), (∀ r, motive (k r)) → motive (.ask c k))
    (p : Client I A) : motive p :=
  Comp.rec (motive := fun _ t => motive t) (fun {_} => ret) (fun {_} => ask) p

theorem frameRun {d : Device S} (p : Client I A) {h f t : Heap I S} {log v}
    (ok : exec d p h = some (log,v,t)) (sep : Apart h f) :
    exec d p (union h f) = some (log,v,union t f) ∧ Apart t f := by
  induction p using clientInd generalizing h t log v with
  | ret => cases ok; exact ⟨rfl,sep⟩
  | ask c k ih =>
    rw [execAsk] at ok ⊢
    cases e : act d h c with
    | none => rw [e] at ok; contradiction
    | some z =>
      obtain ⟨r,s⟩ := z
      obtain ⟨q,safe⟩ := frameStep e sep
      rw [q]
      rw [e] at ok; dsimp only at ok ⊢
      cases w : exec d (k r) s with
      | none => rw [w] at ok; contradiction
      | some z =>
        obtain ⟨l,x,y⟩ := z
        rw [w] at ok
        cases ok
        obtain ⟨a,b⟩ := ih r w safe
        rw [a]
        exact ⟨rfl,b⟩

def Triple (d : Device S) (p : Client I A) (P : Assertion I S)
    (Q : List (Event I) → A → Assertion I S) :=
  ∀ h, P h → ∃ l v t, exec d p h = some (l,v,t) ∧ Q l v t

theorem tripleWP (d : Device S) (p : Client I A) P Q :
    Triple d p P Q ↔ ∀ h, P h → wp (handler d) p h (fun z => Q z.1 z.2.1 z.2.2) := by
  simp only [Triple,wpExact,Prod.exists,exec,eval,handler]

theorem frame {d : Device S} {p : Client I A} {P Q} (ok : Triple d p P Q)
    (F : Assertion I S) : Triple d p (star P F) (fun l v => star (Q l v) F) := by
  rintro _ ⟨h,f,⟨sep,rfl⟩,hp,hf⟩
  obtain ⟨l,v,t,e,q⟩ := ok h hp
  obtain ⟨run,disj⟩ := frameRun p e sep
  exact ⟨l,v,_,run,t,f,⟨disj,rfl⟩,q,hf⟩

end Yuta.K97
