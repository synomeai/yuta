import K97.Algebra
namespace Yuta.K97
open Research.K76 K96

variable {I S T U A : Type}
-- Exact deterministic simulation, including outer failure.
def Refines (m : Machine I S) (n : Machine I T) (view : S → T) :=
  ∀ s c, n (view s) c = (m s c).map (Prod.map id view)

theorem compose {m : Machine I S} {n : Machine I T} {o : Machine I U}
    {f : S → T} {g : T → U} (a : Refines m n f) (b : Refines n o g) :
    Refines m o (g ∘ f) := by
  intro s c
  rw [Function.comp_apply,b,a]
  cases m s c <;> rfl

theorem liftRun {m : Machine I S} {n : Machine I T} {f : S → T}
    (cert : Refines m n f) (p : Client I A) (s : S) :
    eval n p (f s) = (eval m p s).map (Prod.map id (Prod.map id f)) := by
  induction p using clientInd generalizing s with
  | ret => rfl
  | ask c k ih =>
    rw [askEval,askEval,cert]
    cases m s c with
    | none => rfl
    | some z =>
      obtain ⟨r,t⟩ := z
      simp only [Option.map,Option.bind,Prod.map,id]
      rw [ih]
      cases eval m (k r) t <;> rfl

variable [DecidableEq I]

-- A frame exists only in the public view. No splitting of concrete memory.
theorem transport {d : Device T} {m : Machine I S} {f : S → Heap I T}
    (cert : Refines m (act d) f) {p : Client I A} {P Q} (ok : Triple d p P Q)
    (F : Assertion I T) (s : S) (pre : star P F (f s)) :
    ∃ l v t, eval m p s = some (l,v,t) ∧ star (Q l v) F (f t) := by
  obtain ⟨l,v,h,e,post⟩ := frame ok F _ pre
  change eval (act d) p (f s) = _ at e
  rw [liftRun cert] at e
  obtain ⟨⟨u,x,y⟩,w,b⟩ := Option.map_eq_some_iff.mp e
  cases b
  exact ⟨u,x,y,w,post⟩

def project (f : S → T) (h : Heap I S) : Heap I T := fun i => (h i).map f

theorem liftPage {a : Device S} {b : Device T} {f : S → T}
    (cert : ∀ s x, b (f s) x = (a s x).map (Prod.map id f)) :
    Refines (act (I := I) a) (act b) (project f) := by
  intro h c
  have upd (t : S) : writeAt (project f h) c.1 (f t) = project f (writeAt h c.1 t) := by
    funext i; by_cases e : i = c.1 <;> simp [project,writeAt,e]
  have read : project f h c.1 = (h c.1).map f := rfl
  cases e : h c.1 with
  | none => simp [act,read,e]
  | some s =>
    cases w : a s c.2 with
    | none => simp [act,read,e,cert,w]
    | some z => cases z; simp [act,read,e,cert,w,upd,Prod.map]

def standard : Device Page := fun p x => some (spec p x)

theorem exchange {a b : Layout} (old : Engine a) (new : Engine b) (ad : Adapter a b) :
    Refines (act (I := I) (invoke old.code)) (act (invoke new.code))
      (fun h i => (h i).bind (convert ad.code)) := by
  have eq : (fun h : Heap I Page => fun i => (h i).bind (convert ad.code)) =
      project (move a b) := by
    funext h i; unfold project; cases h i <;> simp [migrated ad.valid]
  rw [eq]
  apply liftPage
  intro s x
  rw [checked old.valid,checked new.valid]
  exact congrArg some ((upgrade a b).square s x)

theorem decodeEngine {a : Layout} (e : Engine a) :
    Refines (act (I := I) (invoke e.code)) (act standard) (project (transform a)) := by
  apply liftPage
  intro s x
  rw [checked e.valid]
  simp [standard,expected,service,Prod.map,inverse]
end Yuta.K97
