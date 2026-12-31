import research.Memory.Compile

/-! The joins chosen for dependent application and splitting do not
affect the generated code. -/
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Mode)

def Aligned (g h : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ c : Binder, h[i]? = some c ∧ Join b.ty c.ty

variable {g h : Ctx} {d : Column} {t : Expr} {e : Frag}

theorem Aligned.push {m : Mode} {x y} (a : Aligned g h) (j : Join x y) :
    Aligned (⟨m,x⟩::g) (⟨m,y⟩::h) := by
  intro i b l
  cases i with
  | zero => simp at l; subst b; exact ⟨_,rfl,j⟩
  | succ i => exact a i b l

theorem Aligned.move {s x y} (a : Aligned g h) (sig : Tidy s) (j : Types s g x y) :
    Types s h x y := by
  have w : Maps s Expr.var g h := by
    intro i b k
    obtain ⟨c,f,p⟩ := a _ _ k
    rw [idRun,id_eq]
    exact .conv (.var f) (p.symm.map (lift (i+1)) (fun u => u.shifted _))
  simpa only [idRun,id_eq] using substitution sig j w

theorem Erase.unique (sig : Tidy d.sig) (l : Erase d g t e) :
    ∀ {h z}, Aligned g h → Erase d h t z → e = z := by
  induction l using Erase.rec
    (motive_2 := fun g ms xs es _ => ∀ {h zs}, Aligned g h → EraseArgs d h ms xs zs → es = zs)
    (motive_3 := fun g k cs es _ => ∀ {h zs}, Aligned g h → EraseArms d h k cs zs → es = zs) with
  | var | univ | fam | pi | sigma => intro _ _ _ q; cases q; rfl
  | lam _ ih =>
    intro _ _ a q
    cases q with
    | lam r => rw [ih (a.push (.refl _)) r]
  | app j v _ _ left right =>
    intro _ _ a q
    cases q with
    | app j' v' x y =>
      obtain ⟨_,rfl,_⟩ := (v.symm.trans ((typeUnique (a.move sig j) j').trans v')).pi
      rw [left a x,right a y]
  | pack v _ ih =>
    intro _ _ a q
    cases q with
    | pack v' z =>
      obtain ⟨rfl,rfl,_⟩ := (v.symm.trans v').sigma
      rw [ih a z]
  | split j v _ _ left right =>
    intro _ _ a q
    cases q with
    | split j' v' x y =>
      obtain ⟨rfl,rfl,p,r⟩ := (v.symm.trans ((typeUnique (a.move sig j) j').trans v')).sigma
      rw [left a x,right ((a.push p).push r) y]
  | intro f row _ ih =>
    intro _ _ a q
    cases q with
    | intro f' row' x =>
      cases f.symm.trans f'
      cases row.symm.trans row'
      rw [ih a x]
  | elim f _ _ _ _ left right =>
    intro _ _ a q
    cases q with
    | elim f' _ _ x y =>
      cases f.symm.trans f'
      rw [left a x,right a y]
  | nil | empty => rename_i q; cases q; rfl
  | skip z _ ih =>
    rename_i a q
    cases q with
    | skip _ r => exact ih a r
    | keep k => simp [z] at k
  | keep z _ _ left right =>
    rename_i a q
    cases q with
    | skip k => simp [z] at k
    | keep _ x y => rw [left a x,right a y]
  | cons _ _ left right =>
    rename_i a q
    cases q with
    | cons x y => rw [left a x,right a y]

theorem compiled_unique {s t p q} (sig : Tidy s)
    (x : Compiles s t p) (y : Compiles s t q) : p = q := by
  obtain ⟨_,a,rfl⟩ := x
  obtain ⟨_,b,rfl⟩ := y
  rw [a.unique sig (fun _ _ k => ⟨_,k,.refl _⟩) b]

end Yuta.Memory
