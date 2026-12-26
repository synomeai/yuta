import Yuta.Kernel.Parameters.Strong
import research.kernel.UK3.Registered

/-! What the checker accepts satisfies the rules, so it terminates. -/
namespace Param
open UK2 UK3 Expr

theorem computed {a b} (h : compute a = .ok b) : Join a b := (Compute.star h).join
def Sound (d : Sig) (n : Nat) := ∀ {live g t p}, infer d n live g t = .ok p → Types d g t p.ty
variable {d : Sig} {n : Nat}

theorem convert {g t a b} (j : Types d g t a) (h : same a b = .ok ()) : Types d g t b := by
  obtain ⟨_,l,r⟩ := common h
  exact .conv j ((computed l).trans (computed r).symm)

theorem arguments (ih : Sound d n) {live g seen bs xs u}
    (ok : checkArgsFrom (fun l => infer d n l g) live seen bs xs = .ok u) : Insts d g seen bs xs := by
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

theorem level {a l} (h : sortLevel a = .ok l) : Join a (.univ l) := by
  unfold sortLevel at h
  rw [bindOK] at h
  obtain ⟨v,h,e⟩ := h
  split at e
  · cases e; exact computed h
  · contradiction

theorem familyFound {k f} (h : family d k = .ok f) : d.find k = some f := by
  unfold family at h
  split at h
  · cases h; assumption
  · contradiction

theorem needed {α β} {c : Prop} [Decidable c] {x : E α} {y : β → E α} {e a}
    (h : (if c then x else (throw e : E β) >>= y) = .ok a) : c ∧ x = .ok a := by
  split at h
  · exact ⟨‹_›,h⟩
  · contradiction
theorem refused {α β} {c : Prop} [Decidable c] {x : E α} {y : β → E α} {e a}
    (h : (if c then (throw e : E β) >>= y else x) = .ok a) : ¬ c ∧ x = .ok a := by
  split at h
  · contradiction
  · exact ⟨‹_›,h⟩

theorem each {α} {f : α → E Unit} {xs : List α} (h : xs.forM f = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forM_eq_forM,List.forM_cons,bindOK] at h
    obtain ⟨_,a,b⟩ := h
    intro y m
    cases m with
    | head => exact a
    | tail _ m => exact ih b y m

theorem branches (ih : Sound d n) {live g k Ps key ps m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      unless idle k x.2.2 do throw "a parameter is used through its binder"
      let s ← branchScope k key ps x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (given .once [] Ps ps (s.expected key x.1.2 x.1.1 m))
      pure (s.recursive,q)) = .ok plans) : Arms d g k Ps key ps m cs := by
  induction cs generalizing plans with
  | nil => exact .empty
  | cons x xs rec =>
    obtain ⟨⟨row,j⟩,bits,b⟩ := x
    rw [List.mapM_cons] at ok
    rw [bindOK] at ok
    obtain ⟨_,one,ok⟩ := ok
    obtain ⟨skip,one⟩ := needed one
    simp only [bindOK,pureOK] at one ok
    obtain ⟨_,scope,_,term,_,eq,_⟩ := one
    obtain ⟨_,tail,_⟩ := ok
    exact .branch scope (idle_iff.mp skip) (convert (ih term) eq) (rec tail)

theorem sound (d : Sig) (n : Nat) : Sound d n := by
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
        exact .global e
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
        exact .app (ih a) (computed ty) (arguments ih u)
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,_,a,l⟩,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (.conv (ih a) (level l)) (computed ty) (arguments ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK,discardOK] at h
        obtain ⟨_,⟨_,_,m,l⟩,_,e,_,eq,_,_,_,_,rfl⟩ := h
        exact .split (ih x) (computed ty) (.conv (ih m) (level l)) (convert (ih e) eq)
      · contradiction
    case fam =>
      obtain ⟨_,f,_,⟨_,u⟩,rfl⟩ := h
      exact .fam (familyFound f) (arguments ih u)
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro (familyFound f) row (arguments ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      obtain ⟨coverage,h⟩ := needed h
      simp at coverage
      rw [bindOK] at h
      obtain ⟨_,x,h⟩ := h
      rw [bindOK] at h
      obtain ⟨ty,e,h⟩ := h
      cases ty <;> try contradiction
      obtain ⟨key,h⟩ := needed h
      cases eq_of_beq key
      obtain ⟨_,h⟩ := needed h
      obtain ⟨len,h⟩ := needed h
      obtain ⟨skip,h⟩ := needed h
      rw [bindOK] at h
      obtain ⟨_,m,h⟩ := h
      rw [bindOK] at h
      obtain ⟨_,land,h⟩ := h
      rw [bindOK] at h
      obtain ⟨_,eq,h⟩ := h
      rw [bindOK] at h
      obtain ⟨_,plans,h⟩ := h
      cases h
      exact .elim (familyFound f) coverage.1 coverage.2 (ih x) (computed e) (eq_of_beq len) (idle_iff.mp skip)
        (convert (.conv (ih m) (computed land)) eq) (branches ih plans)

theorem kind {d g a small why} (h : isType d g a small why = .ok ()) : ∃ l, Types d g a (.univ l) ∧ (small = true → l = 0) := by
  simp only [isType,bindOK] at h
  obtain ⟨p,i,l,e,z⟩ := h
  refine ⟨l,.conv (sound d _ i) (level e),fun s => ?_⟩
  subst s
  simpa [throw,throwThe,MonadExceptOf.throw,pure,Except.pure] using z

theorem paramTypes {d g as} (h : telescope d false g as = .ok ()) : ParamTypes d g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    simp only [telescope,bindOK] at h
    obtain ⟨_,a,b⟩ := h
    obtain ⟨l,t,_⟩ := kind a
    exact ⟨⟨l,t⟩,ih b⟩

theorem indexTypes {d g as} (h : telescope d true g as = .ok ()) : IndexTypes d g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    simp only [telescope,bindOK] at h
    obtain ⟨_,a,b⟩ := h
    obtain ⟨l,t,z⟩ := kind a
    cases z rfl
    exact ⟨t,ih b⟩

theorem rowTypes {d f res i g fs} (h : fields d f .none res i g fs = .ok ()) : RowTypes d f.shape.indices res g fs := by
  induction fs generalizing i g with
  | nil =>
    simp only [fields,checkArgs,discardOK] at h
    obtain ⟨_,h⟩ := h
    exact arguments (sound d _) h
  | cons x fs ih =>
    cases x with
    | stored b =>
      simp only [fields,bindOK] at h
      obtain ⟨_,a,_,_,h⟩ := h
      obtain ⟨l,t,z⟩ := kind a
      cases z rfl
      refine ⟨t,?_⟩
      split at h
      · obtain ⟨_,_,h⟩ := bindOK.mp h; exact ih (needed h).2
      · exact ih h
    | child m ix =>
      simp only [fields,bindOK,checkArgs,discardOK] at h
      obtain ⟨_,⟨_,a⟩,_,_,h⟩ := h
      refine ⟨arguments (sound d _) a,?_⟩
      split at h
      · obtain ⟨_,_,h⟩ := bindOK.mp h; exact ih (needed h).2
      · exact ih h

theorem free {d k} (h : ¬ taken d k = true) : Fresh d k := by
  simp only [taken,Bool.or_eq_true,not_or,beq_iff_eq,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem accepted {d f} (D : Declared d) (h : accept d f = .ok ()) : Declared (d.data f) := by
  unfold accept at h
  obtain ⟨fresh,h⟩ := refused h
  obtain ⟨un,h⟩ := needed h
  obtain ⟨sc,h⟩ := needed h
  simp only [bindOK] at h
  obtain ⟨_,ps,_,is,h⟩ := h
  have rows : (f.shape.rows.forM fun row => fields d f .none row.result f.params (context f.params f.shape) (row.fields.drop f.params)) = .ok () := by
    split at h
    · exact (needed h).2
    · exact h
  have un : uniform f.params f.shape = true := by
    cases u : uniform f.params f.shape with
    | true => rfl
    | false => rw [u] at un; exact absurd un (by decide)
  exact .data D (free fresh) un sc (paramTypes ps) (indexTypes is) fun row m => rowTypes (each rows row m)

theorem built {d f d'} (D : Declared d) (h : add d f = .ok d') : Declared d' := by
  simp only [add,bindOK,pureOK] at h
  obtain ⟨_,a,rfl⟩ := h
  exact accepted D a

theorem assumed {d c d'} (D : Declared d) (h : assume d c = .ok d') : Declared d' := by
  unfold assume at h
  obtain ⟨fresh,h⟩ := refused h
  obtain ⟨fix,h⟩ := needed h
  simp only [bindOK] at h
  obtain ⟨_,ty,_,_,h⟩ := h
  obtain ⟨l,t,_⟩ := kind ty
  have eq : d.const c = d' := by
    split at h
    · obtain ⟨_,_,h⟩ := bindOK.mp h
      exact Except.ok.inj (needed h).2
    · exact Except.ok.inj h
  subst eq
  exact .const D (free fresh) fix t

theorem halts {d n live g t p} (D : Declared d) (w : Formed d g) (h : infer d n live g t = .ok p) : SN t :=
  strong D w (sound d n h)
#print axioms halts
end Param
