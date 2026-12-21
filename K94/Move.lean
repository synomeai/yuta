import K93.Environment

namespace Yuta.K94
open K92 K93

private theorem attachedM (ts : List T) (f : T → Check T) :
    ts.attach.mapM (fun x => f x.val) = ts.mapM f := by
  conv => rhs; rw [← List.attach_map_subtype_val ts, List.mapM_map]
  rfl

theorem attachedI (ts : List T) (f : Nat → T → T) :
    ts.attach.mapIdx (fun i x => f i x.val) = ts.mapIdx f := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx,List.getElem?_mapIdx]
  have h := congrArg (fun xs : List T => xs[i]?) (List.attach_map_subtype_val ts)
  simp only [List.getElem?_map] at h
  rw [← h]
  simp

def idx (e : Env) (i : Nat) := (e[i]?.getD default).indices.length
def arity (e : Env) (i : Nat) (f : Bool) (j : Nat) :=
  slots ((e[i]?.getD default).ctors[j]?.getD default) f

structure Layout (m : Map) (e e' : Env) : Prop where
  indices : ∀ i k, resolve m i = .ok k → idx e i = idx e' k
  branches : ∀ i k, resolve m i = .ok k → ∀ f j, arity e i f j = arity e' k f j

abbrev Action := Nat → Nat → T
def Moves (m : Map) (s r : Action) := ∀ d i, relocate m (s d i) = .ok (r d i)

variable {m : Map} {e e' : Env} {s r : Action}
private def Each (m : Map) (e e' : Env) (s r : Action) (ts : List T) :=
  ∀ (d : Nat → Nat), (ts.mapIdx fun j => walk e s (d j)).mapM (relocate m) =
    (do let us ← ts.mapM (relocate m); pure (us.mapIdx fun j => walk e' r (d j)))

private theorem flat {ts : List T} (h : Each m e e' s r ts) (d : Nat) :
    (ts.map (walk e s d)).mapM (relocate m) =
    (do let us ← ts.mapM (relocate m); pure (us.map (walk e' r d))) := by
  have c (l : List T) (f : T → T) : l.mapIdx (fun _ => f) = l.map f := by
    induction l <;> simp_all
  simpa only [c] using h (fun _ => d)

theorem moveWalk (l : Layout m e e') (a : Moves m s r) (t : T) (d : Nat) :
    relocate m (walk e s d t) =
    (do let u ← relocate m t; pure (walk e' r d u)) := by
  induction t using T.rec (motive_2 := Each m e e' s r) generalizing d with
  | v i =>
    rw [walk, relocate]
    split
    · rw [relocate]; simp [walk, *]
    · rw [a]; simp [walk, *]; rfl
  | nil => intro; simp
  | cons x xs hx hxs =>
    intro f
    simp only [List.mapIdx_cons,List.mapM_cons,hx,hxs _,bind_assoc,pure_bind]
  | fam i ps is hp hi =>
    simp only [walk,relocate,List.attach_map_val,attachedM,flat hp,flat hi,bind_assoc,pure_bind]
  | mk i j ps xs hp hx =>
    simp only [walk,relocate,List.attach_map_val,attachedM,flat hp,flat hx,bind_assoc,pure_bind]
  | elim i f x p bs hx hp hb =>
    simp only [walk,relocate,attachedM,attachedI,hx,hp,hb _,bind_assoc,pure_bind]
    cases h : resolve m i with
    | error => rfl
    | ok k =>
      have u := l.indices i k h
      have v := l.branches i k h f
      simp only [idx,arity] at u v
      simp only [u,v]
      rfl
  | _ => simp only [walk,relocate, *,bind_assoc,pure_bind]
theorem moveLift (l : Layout m e e') {t u : T} (h : relocate m t = .ok u) (n : Nat) :
    relocate m (liftT e n t) = .ok (liftT e' n u) := by
  unfold liftT
  have a : Moves m (fun d i => .v (i+n+d)) (fun d i => .v (i+n+d)) := by
    intro d i; rw [relocate]; rfl
  rw [moveWalk l a, h]; rfl

theorem moveSubst (l : Layout m e e') {t u : T} (h : relocate m t = .ok u)
    {σ τ : Nat → T} (a : ∀ i, relocate m (σ i) = .ok (τ i)) :
    relocate m (substT e σ t) = .ok (substT e' τ u) := by
  unfold substT
  rw [moveWalk l (r := fun d i => liftT e' d (τ i)) (fun d i => moveLift l (a i) d),h]
  rfl

theorem movePlug (l : Layout m e e') {t u : T} (h : relocate m t = .ok u)
    {xs ys : List T} (a : xs.mapM (relocate m) = .ok ys) :
    relocate m (plug e xs t) = .ok (plug e' ys u) := by
  have aux : xs.length = ys.length ∧ ∀ (i v : Nat),
      relocate m (xs[i]?.getD (.v v)) = .ok (ys[i]?.getD (.v v)) := by
    induction xs generalizing ys with
    | nil =>
      cases a
      refine ⟨rfl, ?_⟩
      intro i v; simp; rw [relocate]; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at a
      cases z : relocate m x <;> rw [z] at a
      · contradiction
      cases q : xs.mapM (relocate m) <;> rw [q] at a
      · contradiction
      cases a
      refine ⟨congrArg Nat.succ (ih q).1, ?_⟩
      intro i v
      cases i with
      | zero => exact z
      | succ i => exact (ih q).2 i v
  apply moveSubst l h
  intro i
  rw [aux.1]
  by_cases hi : i < xs.length
  · rw [List.getElem?_reverse hi, List.getElem?_reverse (aux.1 ▸ hi : i < ys.length),aux.1]
    apply aux.2
  · rw [List.getElem?_eq_none (by simp; omega : xs.reverse.length ≤ i),
        List.getElem?_eq_none (by simp; omega : ys.reverse.length ≤ i)]
    simp; rw [relocate]; rfl

end Yuta.K94
