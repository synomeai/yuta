import Yuta.Kernel.OneContext.Unsettled
import Yuta.Kernel.OneContext.Data

/-! The former rules are frozen here for comparison. We only need to copy
rules that depend on the judgment, directly or through their premises. -/
namespace OneContext.Unsettled
open M1.Total (earlier)
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)

namespace Old

def Asks (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true → Copyable d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def Gives (d : Sig) (g : Ctx) (m : Mode) (x : Expr) : Prop := m = .copied → Copyable d (marks g) x

def Filled (d : Sig) (g : Ctx) (need : List Nat) (xs : List Expr) : Prop :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copyable d (marks g) x

mutual
/-- `t` shows its evidence and pays `u` for the names. -/
inductive Admit (D : Fams) : Scope → Bool → Expr → Uses → Prop where
  | var : i < S.names.length → Admit D S live (.var i) (delta i)
  | univ : Admit D S live (.univ l) zero
  | pi : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.pi k b a e) zero
  | sigma : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Asks D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.sigma b c a e) zero
  | lam : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) live e v →
      (live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))) → Admit D S live (.lam k b a e) (tail v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S false a w → Admit D S (live && b.consumes) x v → Admit D (S.put b (S.at_ x)) live e u →
      (live = true → Fits b (u 0)) → Admit D S live (.app (.lam k b a e) x) (plus (times b.weight v) (tail u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a e) → Admit D S live f u → Admit D S (live && b.consumes) x v →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S live (.app f x) (plus u (times b.weight v))
  | pack : Join (S.at_ a) (.sigma b c l r) → Admit D S false a w → Admit D S (live && b.consumes) x u → Admit D S (live && c.consumes) y v →
      Gives D.sig S.ctx b (S.at_ x) → Gives D.sig S.ctx c (S.at_ y) →
      Admit D S live (.pack a x y) (plus (times b.weight u) (times c.weight v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a e) → TypeOf D.sig S.ctx (.sigma b c a e) → Admit D S live x u →
      Admit D (S.bind (.index (.sigma b c a e))) false m w → Admit D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v →
      (live = true → Fits b (v 1) ∧ Fits c (v 0)) → Admit D S live (.split x m t) (plus u (tail (tail v)))
  | fam : D.sig.find key = some f → Hands D S false (f.shape.indices.map fun _ => .index) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.fam key xs) zero
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Hands D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Admit D S false m w → Admit D S live x u → Branches D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Admit D S live (.elim key p m bs x) (plus u (spent ps))
/-- Arguments for binders of these modes. -/
inductive Hands (D : Fams) : Scope → Bool → List Mode → List Expr → Uses → Prop where
  | nil : Hands D S live [] [] zero
  | cons : Admit D S (live && b.consumes) x u → Gives D.sig S.ctx b (S.at_ x) → Hands D S live bs xs v →
      Hands D S live (b::bs) (x::xs) (plus (times b.weight u) v)
inductive Branches (D : Fams) : Scope → Bool → Nat → String → Cases → Bills → Prop where
  | empty : Branches D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Admit D S live arm u → Branches D S live n key rest ps →
      Branches D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

structure ItemOK (D : Fams) (S : Scope) (i : Item) : Prop where
  type : TypeOf D.sig S.ctx (S.at_ i.ty)
  shown : ∃ u, Admit D S false i.ty u
  body : ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧ Gives D.sig S.ctx i.mode (S.at_ t) ∧
    ∃ u, Admit D S i.mode.consumes t u ∧ (i.mode.consumes = true → Reusable S.frame u)

inductive Built (D : Fams) : List Item → Prop where
  | nil : Built D []
  | cons : Built D is → ItemOK D (scope is) i → Built D (i::is)

structure TermOK (D : Fams) (S : Scope) (t a : Expr) (u : Uses) : Prop where
  typed : Types D.sig S.ctx (S.at_ t) (S.at_ a)
  admit : Admit D S true t u
  budget : Budget S.frame u

def TypeW (D : Fams) (g : Ctx) (a : Expr) := TypeOf D.sig g (still a) ∧ ∃ u, Admit D (over g) false a u
def SmallW (D : Fams) (g : Ctx) (a : Expr) := Types D.sig g (still a) (.univ 0) ∧ ∃ u, Admit D (over g) false a u

def ParamsW (D : Fams) (need : List Nat) : Nat → Ctx → List Expr → Prop
  | _,_,[] => True
  | i,g,a::as => TypeW D g a ∧ ParamsW D need (i+1) (⟨pmode need i,still a⟩::g) as
def IndexW (D : Fams) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => SmallW D g a ∧ IndexW D (.index (still a)::g) as

def FieldW (D : Fams) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) :=
  Asks D.sig g ⟨b.mode,still b.ty⟩ ∧ (f.share.isSome = true → b.mode.consumes = true → Copyable D.sig (allowed f i g) (still b.ty))

def RowW (D : Fams) (f : Decl) (result : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => earlier f.name (result.map still) = true ∧ SmallW D g (.fam f.name result)
  | i,g,a::fs => QuietW f.name a ∧ SmallW D g (a.binding f.name).ty ∧ FieldW D f i g (a.binding f.name) ∧
      RowW D f result (i+1) (⟨(a.binding f.name).mode,still (a.binding f.name).ty⟩::g) fs

def HeadW (D : Fams) (f : Decl) (need : List Nat) :=
  Fresh D.sig f.name ∧ uniform f.params (declStill f).shape = true ∧ familyScoped f.name (declStill f).shape = true ∧
  (∀ s, f.share = some s → ∀ i ∈ s, i < f.params) ∧ (∀ i ∈ need, i < f.params) ∧
  ParamsW D need 0 [] (f.shape.indices.take f.params) ∧
  IndexW D (paramCtx need 0 [] (f.shape.indices.take f.params)) (f.shape.indices.drop f.params)

def DataOK (D : Fams) (f : Decl) (need : List Nat) := HeadW D f need ∧
  ∀ r ∈ f.shape.rows, RowW (D.opened f need) f r.result f.params (paramCtx need 0 [] (f.shape.indices.take f.params)) (r.fields.drop f.params)

inductive Tabled : Fams → Prop where
  | nil : Tabled {sig := {}}
  | push : Tabled D → DataOK D f need → Tabled (D.push f need)

end Old

variable {D : Fams} {S : Scope} {g : Ctx} {d : Sig}

/-! ## The old evidence always suffices -/

theorem forgetAdmit {live t u} (a : Old.Admit D S live t u) : Admit D S live t u := by
  induction a using Old.Admit.rec
    (motive_2 := fun S live ms xs u _ => Hands D S live ms xs u)
    (motive_3 := fun S live n k cs ps _ => Branches D S live n k cs ps) with
  | var l => exact .var l
  | univ => exact .univ
  | pi q _ _ x y => exact .pi (fun m => forget (q m)) x y
  | sigma q r _ _ x y => exact .sigma (fun m => forget (q m)) (fun m => forget (r m)) x y
  | lam q _ _ c x y => exact .lam (fun m => forget (q m)) x y c
  | redex q ty j g _ _ _ c x y z =>
    exact .redex (fun m => forget (q m)) ty j (fun m => forget (g m)) x y z c
  | app no f _ _ q x y => exact .app no f x y (fun m => forget (q m))
  | pack v _ _ _ q r x y z => exact .pack v x y z (fun m => forget (q m)) (fun m => forget (r m))
  | split f ty _ _ _ c x y z => exact .split f ty x y z c
  | fam f _ q x => exact .fam f x fun i m y e => forget (q i m y e)
  | intro f t _ q x => exact .intro f t x fun i m y e => forget (q i m y e)
  | elim f l b _ _ _ x y z => exact .elim f l b x y z
  | nil => exact .nil
  | cons _ q _ x y => exact .cons x (fun m => forget (q m)) y
  | empty => exact .empty
  | branch s _ _ x y => exact .branch s x y

/-! ## Recover a normal witness from the independent typing premises -/

theorem asks (ok : Ready d) (w : Formed d g) {b : Binder} (j : TypeOf d g b.ty) (q : Asks d g b) :
    Old.Asks d g b := fun m => (same (typeSN ok w j)).mp (q m)

theorem gives (ok : Ready d) (w : Formed d g) {m x} (j : Has d g x) (q : Gives d g m x) :
    Old.Gives d g m x := fun e => (same (ok.strong w j.choose_spec)).mp (q e)

theorem filled (ok : Ready d) (w : Formed d g) {ns xs} (j : ∀ x ∈ xs, Has d g x) (q : Filled d g ns xs) :
    Old.Filled d g ns xs := fun i m x e => (same (ok.strong w (j x (List.mem_of_getElem? e)).choose_spec)).mp (q i m x e)

theorem restore (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    Formed D.sig S.ctx → Has D.sig S.ctx (S.at_ t) → Old.Admit D S live t u := by
  induction a using Admit.rec
    (motive_2 := fun S live ms xs u _ => Formed D.sig S.ctx → (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) → Old.Hands D S live ms xs u)
    (motive_3 := fun S live n k cs ps _ => Formed D.sig S.ctx → (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) → Old.Branches D S live n k cs ps) with
  | var l => intro _ _; exact .var l
  | univ => intro _ _; exact .univ
  | pi q _ _ x y =>
    intro w j
    rw [atPi] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .pi (asks ok w u q) (x w ⟨_,u.choose_spec⟩) (y (.cons w u.choose_spec) ⟨_,v.choose_spec⟩)
  | sigma q r _ _ x y =>
    intro w j
    rw [atSigma] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .sigma (asks ok w u q) (asks ok (.cons w u.choose_spec) v r)
      (x w ⟨_,u.choose_spec⟩) (y (.cons w u.choose_spec) ⟨_,v.choose_spec⟩)
  | lam q _ _ c x y =>
    intro w j
    rw [atLam] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .lam (asks ok w u q) (x w ⟨_,u.choose_spec⟩) (y (.cons w u.choose_spec) v) c
  | redex q ty arg g _ _ _ c a x y =>
    intro w j
    rw [atRedex] at j
    exact .redex (asks ok w ty q) ty arg (gives ok w ⟨_,arg⟩ g)
      (a w ⟨_,ty.choose_spec⟩) (x w ⟨_,arg⟩) (y w j) c
  | app no f _ _ q x y =>
    intro w j
    rw [atApp no] at j
    obtain ⟨_,_,_,_,_,z⟩ := needs j.choose_spec
    exact .app no f (x w ⟨_,f⟩) (y w ⟨_,z⟩) (gives ok w ⟨_,z⟩ q)
  | pack v _ _ _ q r a b c =>
    intro w j
    rw [atPack] at j
    obtain ⟨⟨_,i⟩,_,_,_,_,_,x,y⟩ := packNeeds j
    exact .pack v (a w ⟨_,i⟩) (b w ⟨_,x⟩) (c w ⟨_,y⟩) (gives ok w ⟨_,x⟩ q) (gives ok w ⟨_,y⟩ r)
  | @split b c a e S _ _ _ _ _ _ _ f ty _ _ _ close x y z =>
    intro w j
    rw [atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j
    obtain ⟨n,t⟩ := splitNeeds ok f j
    obtain ⟨l,r⟩ := needs ty.choose_spec
    exact .split f ty (x w ⟨_,f⟩) (y (.cons w ty.choose_spec) ⟨_,n.choose_spec⟩)
      (z (.cons (.cons w l.choose_spec) r.choose_spec) ⟨_,t⟩) close
  | fam f _ q x =>
    intro w j
    rw [atFam] at j
    obtain ⟨_,_,i⟩ := declNeeds j
    exact .fam f (x w (allMap (instHas i))) (filled ok w (instHas i) q)
  | intro f t _ q x =>
    intro w j
    rw [atIntro] at j
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    exact .intro f t (x w (allMap (instHas i))) (filled ok w (instHas i) q)
  | elim f lp lb _ _ _ x y z =>
    intro w j
    rw [atElim] at j
    obtain ⟨_,_,_,_,lp',lb',s,_,_,n,i⟩ := declNeeds j
    exact .elim f lp lb (x w ⟨_,n⟩) (y w ⟨_,s⟩) (z w (casesMem (allMap (armsAll lp' lb' i))))
  | nil => exact .nil
  | cons _ q _ x y =>
    rename_i w j
    have t := j _ (List.mem_cons_self ..)
    exact .cons (x w t) (gives ok w t q) (y w fun x n => j x (List.mem_cons_of_mem _ n))
  | empty => exact .empty
  | branch s _ _ x y =>
    rename_i w j
    exact .branch s (x w (j _ (List.mem_cons_self ..))) (y w fun c n => j c (List.mem_cons_of_mem _ n))

theorem admit_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {live t u} (j : Has D.sig S.ctx (S.at_ t)) :
    Admit D S live t u ↔ Old.Admit D S live t u :=
  ⟨fun a => restore ok a w j,forgetAdmit⟩

theorem termOK_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {t a u} :
    TermOK D S t a u ↔ Old.TermOK D S t a u :=
  ⟨fun h => ⟨h.typed,restore ok h.admit w ⟨_,h.typed⟩,h.budget⟩,
   fun h => ⟨h.typed,forgetAdmit h.admit,h.budget⟩⟩

/-- The actual decision also checks the written result type. -/
theorem termR_iff (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    @decide _ (termR ok n t a) = true ↔
      TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Old.Admit D S false a u) ∧ ∃ u, Old.TermOK D S t a u := by
  rw [@decide_eq_true_iff _ (termR ok n t a)]
  exact and_congr_right fun j =>
    and_congr (exists_congr fun _ => admit_iff ok n.formed ⟨_,j.choose_spec⟩)
      (exists_congr fun _ => termOK_iff ok n.formed)

theorem itemOK_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {i} :
    ItemOK D S i ↔ Old.ItemOK D S i := by
  constructor
  · intro h
    obtain ⟨u,a⟩ := h.shown
    refine ⟨h.type,⟨u,restore ok a w ⟨_,h.type.choose_spec⟩⟩,fun t e => ?_⟩
    obtain ⟨j,q,v,b,r⟩ := h.body t e
    exact ⟨j,gives ok w ⟨_,j⟩ q,v,restore ok b w ⟨_,j⟩,r⟩
  · intro h
    obtain ⟨u,a⟩ := h.shown
    refine ⟨h.type,⟨u,forgetAdmit a⟩,fun t e => ?_⟩
    obtain ⟨j,q,v,b,r⟩ := h.body t e
    exact ⟨j,fun m => forget (q m),v,forgetAdmit b,r⟩

theorem formed {is} (h : Built D is) : Formed D.sig (scope is).ctx := by
  induction h with
  | nil => exact .nil
  | @cons is i _ j ih =>
    unfold scope Scope.add
    cases i.body with
    | none => exact .cons ih j.type.choose_spec
    | some => exact ih

theorem built_iff (ok : Ready D.sig) {is} : Built D is ↔ Old.Built D is := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons a j ih => exact .cons ih ((itemOK_iff ok (formed a)).mp j)
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih ((itemOK_iff ok (formed ih)).mpr j)

/-! ## Declarations

A row checks each stored type in the context of its predecessors. The
`SmallW` premise supplies the type needed by both parts of `FieldW`. -/

theorem typeW_iff (ok : Ready D.sig) (w : Formed D.sig g) {a} :
    TypeW D g a ↔ Old.TypeW D g a :=
  and_congr_right fun j => exists_congr fun _ => admit_iff ok w ⟨_,j.choose_spec⟩

theorem smallW_iff (ok : Ready D.sig) (w : Formed D.sig g) {a} :
    SmallW D g a ↔ Old.SmallW D g a :=
  and_congr_right fun j => exists_congr fun _ => admit_iff ok w ⟨_,j⟩

theorem paramsW_iff (ok : Ready D.sig) (w : Formed D.sig g) {need i as} :
    ParamsW D need i g as ↔ Old.ParamsW D need i g as := by
  induction as generalizing i g with
  | nil => exact Iff.rfl
  | cons a as ih =>
    rw [ParamsW,Old.ParamsW,← typeW_iff ok w]
    exact and_congr_right fun h => ih (.cons w h.1.choose_spec)

theorem indexW_iff (ok : Ready D.sig) (w : Formed D.sig g) {as} :
    IndexW D g as ↔ Old.IndexW D g as := by
  induction as generalizing g with
  | nil => exact Iff.rfl
  | cons a as ih =>
    rw [IndexW,Old.IndexW,← smallW_iff ok w]
    exact and_congr_right fun h => ih (.cons w h.1)

theorem fieldW_iff (ok : Ready D.sig) (w : Formed D.sig g) {f i b} (j : TypeOf D.sig g (still b.ty)) :
    FieldW D f i g b ↔ Old.FieldW D f i g b :=
  ⟨fun h => ⟨asks ok w j h.1,fun a c => (same (typeSN ok w j)).mp (h.2 a c)⟩,
   fun h => ⟨fun m => forget (h.1 m),fun a c => forget (h.2 a c)⟩⟩

theorem rowW_iff (ok : Ready D.sig) (w : Formed D.sig g) {f res i fs} :
    RowW D f res i g fs ↔ Old.RowW D f res i g fs := by
  induction fs generalizing i g with
  | nil => rw [RowW,Old.RowW,smallW_iff ok w]
  | cons a fs ih =>
    rw [RowW,Old.RowW,← smallW_iff ok w]
    exact and_congr_right fun _ => and_congr_right fun h =>
      and_congr (fieldW_iff ok w ⟨0,h.1⟩) (ih (.cons w h.1))

theorem headW_iff (ok : Ready D.sig) {f need} : HeadW D f need ↔ Old.HeadW D f need := by
  unfold HeadW Old.HeadW
  rw [← paramsW_iff ok .nil]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h =>
      indexW_iff ok (h.formed .nil)

theorem dataOK_iff (K : Declared D.sig) {f need} : DataOK D f need ↔ Old.DataOK D f need := by
  rw [DataOK,Old.DataOK,← headW_iff K.ready]
  exact and_congr_right fun h => forall_congr' fun _ => forall_congr' fun _ =>
    rowW_iff (h.header K).ready (ParamsW.opened K h)

theorem tabled_iff : Tabled D ↔ Old.Tabled D := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | push t j ih => exact .push ih ((dataOK_iff t.table.1).mp j)
  · intro h
    induction h with
    | nil => exact .nil
    | push _ j ih => exact .push ih ((dataOK_iff ih.table.1).mpr j)

/-- Starting with checked declarations and entries discharges all ambient
hypotheses. Keep the written result type and the exact bill fixed. -/
theorem program_iff {is t a u} :
    (Tabled D ∧ Built D is ∧ TermOK D (scope is) t a u) ↔
    (Old.Tabled D ∧ Old.Built D is ∧ Old.TermOK D (scope is) t a u) := by
  rw [← tabled_iff]
  refine and_congr_right fun h => ?_
  have ok := h.table.2.ready
  rw [← built_iff ok]
  exact and_congr_right fun b => termOK_iff ok (formed b)

#print axioms termOK_iff
#print axioms termR_iff
#print axioms itemOK_iff
#print axioms built_iff
#print axioms dataOK_iff
#print axioms tabled_iff
#print axioms program_iff
end OneContext.Unsettled
