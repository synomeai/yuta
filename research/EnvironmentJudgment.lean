import Yuta.Kernel.Judgment
import research.NormalizationReplay
import Yuta.Kernel.SubstitutionAction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term

theorem common {a b : Expr} (h : same a b = .ok ()) :
    ∃ t, compute a = .ok t ∧ compute b = .ok t := by
  unfold same at h
  obtain ⟨x,hx,hy⟩ := bindOK.mp h
  obtain ⟨y,hy,test⟩ := bindOK.mp hy
  split at test
  · rename_i eq
    exact ⟨x,hx,(eq_of_beq eq).symm ▸ hy⟩
  · contradiction

theorem sharing {a b : Expr} (h : same a b = .ok ()) (data : List String) :
    (compute a).toOption.map (shareShape data) =
    (compute b).toOption.map (shareShape data) := by
  obtain ⟨_,ha,hb⟩ := common h
  rw [ha,hb]

/-- The receipt contains exactly the demand measured from zero. Its subtype
already supplies the budget proof, including for open requests. -/
theorem batchAt_iff {n d g ps closed} {r : Budgeted (resources d g)} :
    batchAt n d g ps closed = .ok r ↔
      ps ≠ [] ∧ measureParts n d g closed zero ps = .ok r.val := by
  cases ps with
  | nil => simp [batchAt]; intro h; contradiction
  | cons p ps =>
    simp only [batchAt,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,bindOK,
      ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
    constructor
    · rintro ⟨u,h,k⟩
      split at k
      · cases k; exact h
      · contradiction
    · intro h
      exact ⟨r.val,h,by rw [dite_eq_left r.property]; rfl⟩

theorem inventory {q : Request} {d : Env} {t : Expr} (h : q.check d t = .ok ()) :
    ∃ u, q.measure d t true = .ok u ∧
      ∀ i : Fin (resources d q.ctx).length,
        YutaUsage.Fits ((resources d q.ctx).get i).mode (u i.val) := by
  obtain ⟨r,ok⟩ := discardOK.mp h
  have m := (batchAt_iff.mp ok).2
  simp only [measureParts,bindOK,Except.ok.injEq] at m
  obtain ⟨u,hm,e⟩ := m
  refine ⟨u,hm,?_⟩
  simpa [← e,zero,YutaUsage.Rig.za] using r.property

theorem accepted {q : Request} {d : Env} {t : Expr} (h : q.check d t = .ok ()) :
    q.form d true = .ok () ∧ ∃ p a, infer d limit true q.ctx t = .ok p ∧
      compute p.ty = .ok a ∧ compute q.expected = .ok a ∧
      ∀ i : Fin (resources d q.ctx).length,
        YutaUsage.Fits ((resources d q.ctx).get i).mode (p.use i.val) := by
  obtain ⟨u,m,b⟩ := inventory h
  unfold Request.measure Request.measureAt at m
  simp only [bindOK,pureOK] at m
  obtain ⟨_,form,p,run,_,eq,rfl⟩ := m
  obtain ⟨a,x,y⟩ := common eq
  exact ⟨form,p,a,run,x,y,b⟩

#print axioms sharing
#print axioms accepted

theorem checkedAudit {q : Request} {d t} (ok : q.check d t = .ok ()) : d.audit true = .ok () := by
  have h := (accepted ok).1
  rw [Request.form,bindOK] at h
  exact h.choose_spec.1

theorem checkedEnv {q : Request} {d t} (ok : q.check d t = .ok ()) : d.scoped = true :=
  Env.auditScoped (checkedAudit ok)

theorem scopedWithoutGlobals {d : Env} (sc : d.scoped = true) :
    Env.scoped {d with globals := []} = true := by
  simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp sc).2

variable {d : Env} {n : Nat}

theorem convert {g t a b} (j : TypesWith Listed (asSig d) g t a) (h : same a b = .ok ()) : TypesWith Listed (asSig d) g t b :=
  by
    obtain ⟨_,l,r⟩ := common h
    exact .conv j (.both l r)

/-- Induction over successful argument checks, retaining the type comparison
and the cost of each argument for the judgments that need them. -/
theorem checkArgsFrom_fold {check : Bool → Expr → E Info} {live seen bs xs u}
    (ok : checkArgsFrom check live seen bs xs = .ok u)
    (P : List Expr → List Binder → List Expr → Uses → Prop)
    (nil : ∀ seen, P seen [] [] (fun _ => 0))
    (cons : ∀ {seen bs xs} {b : Binder} {x p v},
      check (live && b.mode.consumes) x = .ok p → same p.ty (subst seen b.ty) = .ok () →
      P (x::seen) bs xs v → P seen (b::bs) (x::xs) (fun i => b.scale (p.use i) + v i)) :
    P seen bs xs u := by
  induction bs generalizing seen xs u with
  | nil =>
    cases xs <;> simp [checkArgsFrom] at ok
    cases ok
    exact nil _
  | cons b bs rec =>
    cases xs with
    | nil => simp [checkArgsFrom,throw] at ok
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨_,a,_,h,_,tail,rfl⟩ := ok
      exact cons a h (rec tail)

theorem arguments (ih : Sound d n) {live g seen bs xs u}
    (ok : checkArgsFrom (fun l => infer d n l g) live seen bs xs = .ok u) :
    Inst d g seen bs xs :=
  checkArgsFrom_fold ok (fun seen bs xs _ => Inst d g seen bs xs)
    (fun _ => .nil) (fun a h tail => .cons (convert (ih a) h) tail)

/-- Recover aligned input and result lists from a successful traversal. -/
theorem mapM_fold {α β : Type} {f : α → E β} {xs ys} (ok : List.mapM f xs = .ok ys)
    (P : List α → List β → Prop) (nil : P [] [])
    (cons : ∀ {x y xs ys}, f x = .ok y → P xs ys → P (x::xs) (y::ys)) : P xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact nil
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at ok
    obtain ⟨_,one,_,tail,rfl⟩ := ok
    exact cons one (rec tail)

theorem mapM_paired {α β : Type} {f : α → E β} {xs ys} (ok : List.mapM f xs = .ok ys) :
    Paired (fun x y => f x = .ok y) xs ys :=
  mapM_fold ok (Paired (fun x y => f x = .ok y)) .nil fun h t => .cons h t

theorem mapMore {α β : Type} {f g : α → E β} (ih : ∀ {x y}, f x = .ok y → g x = .ok y)
    {xs ys} (h : List.mapM f xs = .ok ys) : List.mapM g xs = .ok ys := by
  refine mapM_fold h (fun xs ys => xs.mapM g = .ok ys) rfl ?_
  intro x y xs ys one tail
  simp only [List.mapM_cons,bindOK,pureOK]
  exact ⟨_,ih one,_,tail,rfl⟩

theorem methods (ih : Sound d n) {live g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : Methods d g key m cs := by
  refine mapM_fold ok (fun cs _ => Methods d g key m cs) .empty ?_
  rintro ⟨⟨row,j⟩,bits,b⟩ _ _ _ one tail
  simp only [bindOK,pureOK] at one
  obtain ⟨_,scope,_,term,_,eq,_⟩ := one
  exact .branch (Yuta.Typing.Ordered.scopeZero.mp scope) .zero (convert (ih term) eq) tail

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
        exact .global (Yuta.Typing.Ordered.listedEntry (List.mem_of_find?_eq_some e) (eq_of_beq name))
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
      · obtain ⟨_,_,eq⟩ := bindOK.mp h; cases eq
        exact .lam (.conv (ih a) (level l)) (ih b)
      · cases h; exact .lam (.conv (ih a) (level l)) (ih b)
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · obtain ⟨_,u,eq⟩ := bindOK.mp h; cases eq
        exact .app (ih a) (.computed ty) (arguments ih u)
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,_,a,l⟩,_,ty,h⟩ := h
      split at h
      · obtain ⟨_,u,eq⟩ := bindOK.mp h; cases eq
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
      exact .fam (Yuta.Typing.Ordered.found f) (arguments ih u)
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        obtain ⟨_,u,eq⟩ := bindOK.mp h; cases eq
        exact .intro (Yuta.Typing.Ordered.found f) row (arguments ih u)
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
            exact .elimZero (Yuta.Typing.Ordered.found f) coverage.1 coverage.2 (convert (.conv (ih m) (.computed land)) eq) (ih x) (.computed ty) (methods ih plans)
          · contradiction
        · contradiction
      · contradiction

end Yuta.Metatheory
