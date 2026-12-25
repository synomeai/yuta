import research.UK3.Compute
import research.UK3.Check
import research.UK3.Action
namespace UK3
open UK2
-- Type layer relative to the declaration table. Usage is accounted separately.
-- Declarative conversion is stable under substitution even if a new
-- redex appears in a domain. No additional rule for typing terms.
inductive View : Expr → Expr → Prop where
  | joined : Join a b → View a b
  | normed : norm n a = .ok b → View a b
  | refl : View a a
  | mapped : View a b → (s : Sub) → View (run s a) (run s b)

inductive Converts : Expr → Expr → Prop where
  | joined : Join a b → Converts a b
  | common : norm n a = .ok t → norm n b = .ok t → Converts a b
  | mapped : Converts a b → (s : Sub) → Converts (run s a) (run s b)
  | reduced : norm n a = .ok b → Converts a b
  | app : Converts f g → Converts a b → Converts (.app f a) (.app g b)
  | refl : Converts a a
abbrev Cases := List ((Row × Nat) × List Bool × Expr)
mutual
inductive Judges (d : Env) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Judges d g (.var i) (lift (i+1) b.ty)
  | global : (e,i) ∈ d.globals.zipIdx → e.name = key → Judges d g (.global key) e.binding.ty
  | univ : Judges d g (.univ l) (.univ (l+1))
  | pi : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e (.univ r) →
      Judges d g (.pi k b a e) (.univ (max l r))
  | sigma : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e (.univ r) →
      Judges d g (.sigma b c a e) (.univ (max l r))
  | lam : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e u →
      Judges d g (.lam k b a e) (.pi k b a u)
  | app : Judges d g f ty → View ty (.pi k b a e) →
      Inst d g [] [⟨b,a⟩] [x] → Judges d g (.app f x) (UK2.subst [x] e)
  | pack : Judges d g s (.univ l) → View s (.sigma b c a e) →
      Inst d g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Judges d g (.pack s x y) s
  | split : Judges d g x ty → View ty (.sigma b c a u) →
      Judges d (.index ty::g) m (.univ l) →
      Judges d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) →
      Judges d g (.split x m e) (UK2.subst [x] m)
  | fam : family d key = .ok f → Inst d g [] (f.indices.map Binder.index) xs →
      Judges d g (.fam key xs) (.univ 0)
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Inst d g [] (row.fields.map (Field.binding key)) xs →
      Judges d g (.intro key j xs) (.fam key (row.result.map (UK2.subst xs.reverse)))
  | elim : family d key = .ok f → routes.length = f.rows.length → bs.length = f.rows.length →
      Judges d g m (motiveTy key f l) → Judges d g x ty → View ty (.fam key ix) →
      Methods d g key m (f.rows.zipIdx.zip (routes.zip bs)) →
      Judges d g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Judges d g t a → Converts a b → Judges d g t b
inductive Inst (d : Env) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Inst d g seen [] []
  | cons : Judges d g x (UK2.subst seen b.ty) → Inst d g (x::seen) bs xs →
      Inst d g seen (b::bs) (x::xs)
inductive Methods (d : Env) : Ctx → String → Expr → Cases → Prop where
  | empty : Methods d g key m []
  | branch : branchScope key row bits m = .ok s → Judges d g arm (s.expected key j row m) →
      Methods d g key m rest → Methods d g key m (((row,j),bits,arm)::rest)
end

-- The checker compares with `compute`. The kernel's own steps reach its result.
theorem View.computed {a b} (h : compute a = .ok b) : View a b := .joined (Compute.star h).join
theorem Converts.computed {a b} (h : compute a = .ok b) : Converts a b := .joined (Compute.star h).join
theorem Converts.both {a b t} (l : compute a = .ok t) (r : compute b = .ok t) : Converts a b :=
  .joined ⟨t,Compute.star l,Compute.star r⟩

theorem bindOK {α β : Type} {u : E α} {f : α → E β} {b : β} :
    (u >>= f) = .ok b ↔ ∃ a, u = .ok a ∧ f a = .ok b := by
  cases u <;> simp [Bind.bind,Except.bind]

theorem pureOK {α : Type} {a b : α} : (pure a : E α) = .ok b ↔ a = b := Except.ok.injEq a b |>.to_iff

variable {d : Env} {n : Nat}
def Sound (d : Env) (n : Nat) := ∀ {live g t p}, infer d n live g t = .ok p → Judges d g t p.ty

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

theorem level {a l} (h : sortLevel a = .ok l) : Converts a (.univ l) := by
  unfold sortLevel at h
  rw [bindOK] at h
  obtain ⟨v,h,e⟩ := h
  split at e
  · cases e
    exact .computed h
  · contradiction

theorem discardOK {α : Type} {u : E α} {v : PUnit} :
    discard u = .ok v ↔ ∃ a, u = .ok a := by
  cases v
  cases u <;> simp <;> first | rfl | exact fun h => nomatch h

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
