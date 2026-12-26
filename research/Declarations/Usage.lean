import research.Declarations.Judgment
import research.UK3.MorphismUses

/-! Counting in one column. The rules are those of `Spends`, with conversion
read in a view. A constant whose mode is `index` counts nothing, so no term
that runs may use it. -/
namespace Decl
open UK2 UK3 Expr
open YutaUsage (Mode Fits)

mutual
inductive Costs (d : Env) (θ : SigMap) : Ctx → Expr → Uses → Prop where
  | var : g[i]? = some b → Costs d θ g (.var i) (delta i)
  | global : (e,i) ∈ d.globals.zipIdx → e.name = key → Costs d θ g (.global key) (delta (g.length+i))
  | univ : Costs d θ g (.univ l) zero
  | pi : Costs d θ g (.pi k b a e) zero
  | sigma : Costs d θ g (.sigma b c a e) zero
  | fam : Costs d θ g (.fam key xs) zero
  | lam : Costs d θ (⟨b,a⟩::g) t u → Fits b (u 0) →
      (k = .many → Capture (resources d g) (tail u)) → Costs d θ g (.lam k b a t) (tail u)
  | app : Types d θ g f ty → Same θ ty (.pi k b a e) → Costs d θ g f u →
      Args d θ g [b] [x] v → Costs d θ g (.app f x) (plus u v)
  | pack : Same θ a (.sigma b c l r) → Args d θ g [b,c] [x,y] u → Costs d θ g (.pack a x y) u
  | split : Types d θ g x ty → Same θ ty (.sigma b c a e) → Costs d θ g x u →
      Costs d θ (⟨c,e⟩::⟨b,a⟩::g) t v → Fits b (v 1) → Fits c (v 0) →
      Costs d θ g (.split x m t) (plus u (tail (tail v)))
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Args d θ g ((row.fields.map (Field.binding key)).map Binder.mode) xs u →
      Costs d θ g (.intro key j xs) u
  | elim : family d key = .ok f → p.length = f.rows.length → bs.length = f.rows.length →
      Costs d θ g x u → Choices d θ g key (f.rows.zipIdx.zip (p.zip bs)) ps → Bill ps v →
      Costs d θ g (.elim key p m bs x) (plus u v)
inductive Args (d : Env) (θ : SigMap) : Ctx → List Mode → List Expr → Uses → Prop where
  | nil : Args d θ g [] [] zero
  | cons : (b.consumes = true → Costs d θ g x u) → Args d θ g bs xs v →
      Args d θ g (b::bs) (x::xs) (plus (times b.weight u) v)
inductive Choices (d : Env) (θ : SigMap) : Ctx → String → Cases → Bills → Prop where
  | empty : Choices d θ g key [] []
  | branch : branchScope key row bits m = .ok b → Costs d θ g arm u →
      Choices d θ g key rest ps → Choices d θ g key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

/-! Filling and extending keep the count -/

/-- `e` has the constants of `d` in the same order, perhaps with other bodies,
and perhaps more. The map moves the demand to the new positions. -/
inductive Longer : List Entry → List Entry → (Uses → Uses) → Prop where
  | nil : Longer [] [] id
  | keep : Longer es fs F → b.name = a.name → b.binding = a.binding → Longer (a::es) (b::fs) (extend F)
  | skip : Longer es fs F → Longer es (b::fs) (insert ∘ F)

theorem idLinear : Linear (id : Uses → Uses) := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩

theorem Longer.linear {es fs F} (w : Longer es fs F) : Linear F := by
  induction w with
  | nil => exact idLinear
  | keep _ _ _ ih => exact ih.extendUp
  | skip _ ih =>
    exact ⟨by simp [ih.empty,insertLinear.empty],by simp [ih.add,insertLinear.add],
      by simp [ih.scale,insertLinear.scale],fun h => insertLinear.arms (ih.arms h)⟩

theorem Longer.found {es fs F} (w : Longer es fs F) : ∀ i a, es[i]? = some a →
    ∃ b j, fs[j]? = some b ∧ b.name = a.name ∧ b.binding = a.binding ∧ F (delta i) = delta j := by
  induction w with
  | nil => simp
  | keep w n t ih =>
    intro i a h
    cases i with
    | zero => cases h; exact ⟨_,0,rfl,n,t,deltaHead w.linear⟩
    | succ i =>
      obtain ⟨b,j,x,y,z,e⟩ := ih i a (by simpa using h)
      exact ⟨b,j+1,by simpa using x,y,z,by rw [deltaSucc,extendInsert,e,← deltaSucc]⟩
  | skip w ih =>
    intro i a h
    obtain ⟨b,j,x,y,z,e⟩ := ih i a h
    exact ⟨b,j+1,by simpa using x,y,z,by rw [Function.comp_apply,e,← deltaSucc]⟩

theorem Longer.capture {es fs F} (w : Longer es fs F) : ∀ u, Capture (es.map Entry.binding) u →
    Capture (fs.map Entry.binding) (F u) := by
  induction w with
  | nil => intro _ _ i b h; simp at h
  | keep _ _ t ih =>
    intro u c i b h
    cases i with
    | zero => exact c 0 b (by simpa [← t] using h)
    | succ i => exact ih (tail u) (fun j b f => c (j+1) b (by simpa using f)) i b (by simpa using h)
  | skip _ ih =>
    intro u c i b h
    cases i with
    | zero => exact .inr rfl
    | succ i => exact ih u c i b (by simpa using h)

/-- The same movement below the local variables `g`. -/
structure Moves (d e : Env) (g : Ctx) (F : Uses → Uses) : Prop where
  linear : Linear F
  vars : ∀ i b, g[i]? = some b → F (delta i) = delta i
  globals : ∀ a i, (a,i) ∈ d.globals.zipIdx → ∃ b j, (b,j) ∈ e.globals.zipIdx ∧ b.name = a.name ∧
    F (delta (g.length+i)) = delta (g.length+j)
  capture : ∀ u, Capture (resources d g) u → Capture (resources e g) (F u)

theorem Longer.moves {d e F} (w : Longer d.globals e.globals F) : Moves d e [] F := by
  refine ⟨w.linear,by simp,fun a i m => ?_,by simpa [resources] using w.capture⟩
  obtain ⟨b,j,x,y,_,z⟩ := w.found i a (List.mem_zipIdx_iff_getElem?.mp m)
  exact ⟨b,j,List.mem_zipIdx_iff_getElem?.mpr x,y,by simpa using z⟩

theorem Moves.next {d e g F} (w : Moves d e g F) (b : Binder) : Moves d e (b::g) (extend F) := by
  refine ⟨w.linear.extendUp,?_,?_,?_⟩
  · intro i c found
    cases i with
    | zero => exact deltaHead w.linear
    | succ i => rw [deltaSucc,extendInsert,w.vars i c (by simpa using found)]
  · intro a i mem
    obtain ⟨c,j,x,y,z⟩ := w.globals a i mem
    exact ⟨c,j,x,y,by rw [List.length_cons,Nat.succ_add,Nat.succ_add,deltaSucc,extendInsert,z,← deltaSucc]⟩
  · intro u cap i c found
    cases i with
    | zero => exact cap 0 c (by simpa [resources] using found)
    | succ i => exact w.capture (tail u) (fun j c f => cap (j+1) c f) i c found

theorem Moves.over {d e F} (w : Moves d e [] F) : ∀ g : Ctx, Moves d e g (besides F g.length)
  | [] => w
  | b::g => (w.over g).next b

/-- What `Types.grow` says of types, for the count. -/
theorem Costs.grow {d e θ σ g t u F} (w : Grows d e) (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t)
    (j : Costs d θ g t u) (f : Moves d e g F) : Costs e σ g t (F u) := by
  induction j using Costs.rec
    (motive_2 := fun g ms xs u _ => ∀ {F}, Moves d e g F → Args e σ g ms xs (F u))
    (motive_3 := fun g k cs u _ => ∀ {F}, Moves d e g F → Choices e σ g k cs (through F u)) generalizing F with
  | var h => rw [f.vars _ _ h]; exact .var h
  | global mem eq =>
    obtain ⟨b,j,m,n,z⟩ := f.globals _ _ mem
    rw [z]; exact .global m (n.trans eq)
  | univ => rw [f.linear.empty]; exact .univ
  | pi => rw [f.linear.empty]; exact .pi
  | sigma => rw [f.linear.empty]; exact .sigma
  | fam => rw [f.linear.empty]; exact .fam
  | lam _ close capture ih => exact .lam (ih (f.next _)) close fun k => f.capture _ (capture k)
  | app fn v _ _ l r' => rw [f.linear.add]; exact .app (fn.grow w cl r) (v.move cl r) (l f) (r' f)
  | pack v _ ih => exact .pack (v.move cl r) (ih f)
  | split x v _ _ a b l r' =>
    rw [f.linear.add]
    exact .split (x.grow w cl r) (v.move cl r) (l f) (r' ((f.next _).next _)) a b
  | intro h tag _ ih => exact .intro (w.fam _ _ h) tag (ih f)
  | elim h a b _ _ bill l r' => rw [f.linear.add]; exact .elim (w.fam _ _ h) a b (l f) (r' f) (f.linear.bill bill)
  | nil => rename_i f; rw [f.linear.empty]; exact .nil
  | cons _ _ x xs =>
    rename_i f
    rw [f.linear.add,f.linear.scale]
    exact .cons (fun c => x c f) (xs f)
  | empty => exact .empty
  | branch s _ _ a b => rename_i f; exact .branch s (a f) (b f)

/-! Unfolding everything -/

theorem Costs.flat {d e θ ρ g t u F} (w : Morphism d e (fun _ => false) ρ) (sig : Signature e)
    (r : ∀ t, ρ.act (θ.act t) = ρ.act t) (j : Costs d θ g t u) (f : Flow d e ρ g F)
    (hi : Usage.Upper (resources d g) u) : Spends e (g.map ρ.binder) (ρ.act t) (F u) := by
  have cl := w.closed
  have eqs : ∀ {a b}, Same θ a b → Join (ρ.act a) (ρ.act b) := fun h => h.move cl r
  induction j using Costs.rec
    (motive_2 := fun g modes xs u _ => ∀ {F}, Flow d e ρ g F →
      Usage.Upper (resources d g) u → Actuals e (g.map ρ.binder) modes (xs.map ρ.act) (F u))
    (motive_3 := fun g key cs u _ => ∀ {F}, Flow d e ρ g F →
      (∀ p ∈ u, Usage.Upper (resources d g) p.2) →
      Alternatives e (g.map ρ.binder) (ρ.fam key) (ρ.cases cs) (through F u))
    generalizing F with
  | @var g i b found =>
    rw [SigMap.act,f.vars i b found]
    exact .var (b := ρ.binder b) (by simp [found])
  | @global a i key g mem eq =>
    subst key
    rw [SigMap.act]
    apply f.globals a i mem
    have m : (resources d g)[g.length+i]? = some a.binding := by
      rw [resources,List.getElem?_append_right (by omega)]
      simp [List.mem_zipIdx_iff_getElem?.mp mem]
    have k := hi _ _ m
    simp only [delta,beq_self_eq_true,ite_true] at k
    cases eq : a.binding.mode with
    | pass => rfl
    | index | copied => rw [eq] at k; contradiction
  | univ => rw [f.linear.empty]; simp only [SigMap.act]; exact .univ
  | pi => rw [f.linear.empty]; simp only [SigMap.act]; exact .pi
  | sigma => rw [f.linear.empty]; simp only [SigMap.act]; exact .sigma
  | fam => rw [f.linear.empty]; simp only [SigMap.act]; exact .fam
  | lam _ close capture body =>
    simp only [SigMap.act]
    exact .lam (body (f.next cl sig _) (hi.bind close)) close (fun k => f.capture _ (capture k))
  | app fn view _ _ l r' =>
    have v := eqs view
    rw [SigMap.act] at v
    rw [SigMap.act,f.linear.add]
    exact .app (fn.flat w sig r) (.joined v) (l f hi.left) (r' f hi.right)
  | pack view _ ih =>
    have v := eqs view
    simp only [SigMap.act] at v ⊢
    exact .pack (.joined v) (ih f hi)
  | split term view _ _ l r' x body =>
    have v := eqs view
    rw [SigMap.act] at v
    rw [SigMap.act,f.linear.add]
    exact .split (term.flat w sig r) (.joined v) (x f hi.left)
      (body ((f.next cl sig _).next cl sig _) ((hi.right.bind l).bind r')) l r'
  | intro found tag _ args =>
    obtain ⟨f',found',tag'⟩ := w.row found tag
    rw [SigMap.act]
    refine .intro found' tag' ?_
    rw [fieldModes]
    exact args f hi
  | elim found lp lb _ _ bill hx hs =>
    obtain ⟨f',found',_,rows⟩ := w.families _ _ found
    simp only [Bool.false_eq_true,ite_false] at rows
    have z := hs f fun _ mem => hi.right.arm (bill.pays mem)
    rw [SigMap.casesZip,← rows] at z
    rw [SigMap.act,f.linear.add]
    exact .elim found' (by simpa [rows] using lp) (by simpa [rows] using lb) (hx f hi.left) z (f.linear.bill bill)
  | nil =>
    rename_i f _
    rw [f.linear.empty]
    exact .nil
  | cons _ _ x xs =>
    rename_i f hi
    rw [f.linear.add,f.linear.scale]
    exact .cons (fun c => x c f (hi.left.arg c)) (xs f hi.right)
  | empty => exact .empty
  | branch scope _ _ arm rest =>
    rename_i f hi
    exact .branch (b := ρ.branch _) (SigMap.onScope cl scope) (arm f (hi _ (List.mem_cons_self ..)))
      (rest f fun p mem => hi p (List.mem_cons_of_mem _ mem))

#print axioms Costs.grow
#print axioms Costs.flat
end Decl
