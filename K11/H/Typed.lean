import K11.Environment

namespace Yuta.K11.H
open K10 K10.Z K10.Z.Conv

variable {n m p r : Nat} {g : Ctx n} {h : Ctx m} {j : Ctx p} {k : Ctx r}

-- K11-H1: morphisms act in the direction of instantiation.
structure Inst (g : Ctx n) (h : Ctx m) where
  args : Sub n m
  typed : Maps g h args

def unit (g : Ctx n) : Inst g g :=
  ⟨Term.var,fun i => by rw [sub_id]; exact ⟨_,.var i,Path.refl.join⟩⟩

def link (a : Inst g h) (b : Inst h j) : Inst g j :=
  ⟨sub b.args ∘ a.args,a.typed.compose b.typed⟩

theorem leftUnit (a : Inst g h) : link (unit g) a = a := rfl
theorem rightUnit (a : Inst g h) : link a (unit h) = a := by
  simp [link,unit,Function.comp_def]
theorem assoc (a : Inst g h) (b : Inst h j) (c : Inst j k) :
    link (link a b) c = link a (link b c) := by
  simp [link,Function.comp_def,sub_sub]

theorem instantiate {t A : Term n} (e : Typed g t A) (a : Inst g h) (b : Inst h j) :
    AtType j (sub b.args (sub a.args t)) (sub (link a b).args A) := by
  rw [sub_sub]
  exact e.substitute (link a b).typed

end Yuta.K11.H

namespace Yuta.K11.H
open K10 K10.Z K10.Z.Conv K10.Z.Transport K10.Z.Rescan K1 Mixed K10.UseTree
variable {n m p : Nat} {g : Ctx n} {h : Ctx m} {j : Ctx p}

-- K11-H4: two independently checked edges. The second column check is local
-- to the actual intermediate demand. No final scan or layout oracle.
theorem twoStage {t A : Term n} {B : Term m} {C : Term p}
    (a : Inst g h) (b : Inst h j) {x q}
    {M : Mat D m n} {N : Mat D p m}
    (src : inferWith norm g t = some A)
    (scan₀ : scan g t = some (x,q)) (ok : legal (modes g) (demand x))
    (sa : safe (modes g) (modes h) M) (sb : safe (modes h) (modes j) N)
    (ca : Columns h a.args M x)
    (cb : ∀ i, (act M (demand x) i).get 0 ≠ 0 →
      ∃ v r, scan j (b.args i) = some (v,r) ∧ demand v = (fun k => N k i))
    (mid : inferWith norm h (sub a.args t) = some B)
    (dst : inferWith norm j (sub (link a b).args t) = some C) :
    Join (sub (link a b).args A) C ∧
    ∃ z r, scan j (sub (link a b).args t) = some (z,r) ∧
    demand z = act (mul N M) (demand x) ∧ legal (modes j) (demand z) ∧
    ∀ (l l' : K7.Layout p), (∀ i, (act (mul N M) (demand x) i).get 1 ≠ 0 → l i = l' i) →
      K7.emit l r = K7.emit l' r := by
  obtain ⟨ab,y,s,e,d,u⟩ := integrated src scan₀ ok a.typed sa ca mid
  have cols : Columns j b.args N y := by unfold Columns; rw [d]; exact cb
  change inferWith norm j (sub (sub b.args ∘ a.args) t) = some C at dst
  rw [← sub_sub] at dst
  obtain ⟨bc,z,r,f,dz,v⟩ := integrated mid e u b.typed sb cols dst
  rw [d,compose] at dz
  rw [sub_sub] at f
  have eq := (ab.replace b.args).trans bc
  rw [sub_sub] at eq
  refine ⟨eq,z,r,f,dz,v,?_⟩
  intro l l' same
  apply Projection.emit_eq
  intro i hi
  apply same
  rw [← dz]
  intro zero
  have nope := scanSilent f i zero
  simp [hi] at nope

end Yuta.K11.H
