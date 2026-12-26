import Yuta.Kernel.UK3.Judgment
import research.kernel.UK2.Normalization
import research.kernel.UK3.Check
import Yuta.Kernel.UK3.Action
namespace UK3
open UK2

variable {d : Env} {n : Nat}

theorem convert {g t a b} (j : Judges d g t a) (h : same a b = .ok ()) : Judges d g t b :=
  by
    obtain ⟨_,l,r⟩ := common h
    exact .conv j (.both l r)

theorem arguments (ih : Sound d n) {live g seen bs xs u}
    (ok : checkArgsFrom (fun l => infer d n l g) live seen bs xs = .ok u) :
    Inst d g seen bs xs := by
  induction bs generalizing seen xs u with
  | nil => cases xs with
    | nil => exact .nil
    | cons => simp [checkArgsFrom,throw] at ok
  | cons b bs rec =>
    cases xs with
    | nil => simp [checkArgsFrom,throw] at ok
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨_,a,_,h,_,tail,_⟩ := ok
      exact .cons (convert (ih a) h) (rec tail)

theorem methods (ih : Sound d n) {live g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : Methods d g key m cs := by
  induction cs generalizing plans with
  | nil => exact .empty
  | cons x xs rec =>
    obtain ⟨⟨row,j⟩,bits,b⟩ := x
    rw [List.mapM_cons] at ok
    simp only [bindOK,pureOK] at ok
    obtain ⟨_,⟨_,scope,_,term,_,eq,_⟩,_,tail,_⟩ := ok
    exact .branch scope (convert (ih term) eq) (rec tail)

theorem sound (d : Env) (n : Nat) : Sound d n := by
  induction n with
  | zero => intro live g t p h; rw [infer] at h; contradiction
  | succ n ih =>
    intro live g t p h
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h

    case univ => subst p; exact .univ
    case var =>
      split at h
      · rename_i e
        cases h
        exact .var e
      · contradiction
    case global =>
      split at h
      · rename_i e
        cases h
        have name := List.find?_some e
        exact .global (List.mem_of_find?_eq_some e) (eq_of_beq name)
      · contradiction
    case pi =>
      obtain ⟨_,⟨_,a,l⟩,_,_,_,⟨_,b,r⟩,rfl⟩ := h
      exact .pi (.conv (ih a) (level l)) (.conv (ih b) (level r))
    case sigma =>
      obtain ⟨_,⟨_,a,l⟩,_,_,_,⟨_,b,r⟩,_,_,rfl⟩ := h
      exact .sigma (.conv (ih a) (level l)) (.conv (ih b) (level r))
    case lam =>
      obtain ⟨_,⟨_,_,a,l⟩,_,_,_,b,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,_,h⟩ := h
        cases h
        exact .lam (.conv (ih a) (level l)) (ih b)
      · cases h
        exact .lam (.conv (ih a) (level l)) (ih b)
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .app (ih a) (.computed ty) (arguments ih u)
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,_,a,l⟩,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (.conv (ih a) (level l)) (.computed ty) (arguments ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK,discardOK] at h
        obtain ⟨_,⟨_,_,m,l⟩,_,e,_,eq,_,_,_,_,rfl⟩ := h
        exact .split (ih x) (.computed ty) (.conv (ih m) (level l)) (convert (ih e) eq)
      · contradiction
    case fam =>
      obtain ⟨_,f,_,⟨_,u⟩,rfl⟩ := h
      exact .fam f (arguments ih u)
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro f row (arguments ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,m,_,land,_,eq,_,x,_,ty,h⟩ := h
        split at h
        · split at h
          · rename_i key
            have e := eq_of_beq key
            subst_vars
            rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            exact .elim f coverage.1 coverage.2 (convert (.conv (ih m) (.computed land)) eq) (ih x) (.computed ty) (methods ih plans)
          · contradiction
        · contradiction
      · contradiction

theorem checkedType {q : Request} {t : Expr} (h : q.check d t = .ok ()) :
    Judges d q.ctx t q.expected := by
  obtain ⟨_,_,_,i,l,r,_⟩ := accepted h
  exact .conv (sound d _ i) (.both l r)
#print axioms checkedType
end UK3
