import Yuta.Kernel.OneContext.Walk

namespace OneContext.Portable
open UK2 UK3 Param

/-- 束縛された変数だけを使い、族と構成子には引数を渡さない項。 -/
def inside (n : Nat) : Expr → Bool
  | .var i => i < n
  | .univ _ => true
  | .pi _ _ a e | .lam _ _ a e => inside n a && inside (n+1) e
  | .fam _ xs | .intro _ _ xs => xs.isEmpty
  | .elim _ _ m bs x => inside n m && inside n x && (bs.map (inside n)).all id
  | _ => false

private structure Near (n : Nat) (s t : Scope) : Prop where
  ctx : s.ctx = t.ctx
  names : ∀ i, i < n → s.names[i]? = t.names[i]?
  sub : ∀ i, i < n → s.sub i = t.sub i

variable {n : Nat} {s t : Scope} {D E : Fams}

private theorem Near.bind (h : Near n s t) (b : Binder) : Near (n+1) (s.bind b) (t.bind b) := by
  refine ⟨by simp [Scope.bind,h.ctx],?_,?_⟩
  · rintro (_|i) hi
    · rfl
    · exact h.names i (Nat.lt_of_succ_lt_succ hi)
  · rintro (_|i) hi
    · rfl
    · simp [Scope.bind,up,h.sub i (Nat.lt_of_succ_lt_succ hi)]

private theorem placed (e : Expr) : ∀ {n s t}, Near n s t → inside n e → s.at_ e = t.at_ e := by
  induction e using Expr.rec (motive_2 := fun es => ∀ {n s t}, Near n s t →
      (es.map (inside n)).all id → placeAll s.sub es = placeAll t.sub es) with
  | var i => intro n s t h g; exact h.sub i (by simpa [inside] using g)
  | pi _ _ _ _ a b | lam _ _ _ _ a b =>
    intro n s t h g
    simp only [inside,Bool.and_eq_true] at g
    have e := b (h.bind (.index (.univ 0))) g.2
    simp only [Scope.at_,Scope.bind] at e
    simp only [Scope.at_,place,e,show place s.sub _ = place t.sub _ from a h g.1]
  | elim _ _ _ _ _ a bs b =>
    intro n s t h g
    simp only [inside,Bool.and_eq_true] at g
    have m := a h g.1.1
    have x := b h g.1.2
    simp only [Scope.at_] at m x
    simp only [Scope.at_,place,m,x,bs h g.2]
  | cons _ _ a b =>
    rename_i n s t h g
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at g
    have e := a h g.1
    simp only [Scope.at_] at e
    simp only [placeAll,e,b h g.2]
  | fam _ xs _ | intro _ _ xs _ =>
    intro n s t h g
    simp [inside] at g
    subst xs; simp [Scope.at_,place,placeAll]
  | _ => intros; simp_all [inside,Scope.at_,place,placeAll]

private def Clear (n : Nat) (u : Uses) := ∀ i, n ≤ i → u i = 0

private theorem free {ps : Bills} (h : ∀ p ∈ ps, Clear n p.2) : Clear n (spent ps) := by
  intro i le
  have z (c : Fin 2) : cost (ps.map fun p => (p.1,⟨.univ 0,p.2⟩)) i c = 0 := by
    unfold cost
    apply ite_eq_left
    rw [List.all_eq_true]
    intro v mem
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    simp only [h p m i le]
    cases c using Fin.cases
    · rfl
    · rename_i j; have : j = 0 := by omega
      subst j; rfl
  unfold spent charge
  simp only [z]
  rw [dite_eq_left (Nat.le_refl _)]
  apply YutaUsage.Grade.ext; intro i; simp [YutaUsage.pair]; rfl

private theorem move {e live u} (sig : D.sig = E.sig) (a : Admit D s live e u) :
    ∀ {n t}, Near n s t → inside n e → Admit E t live e u ∧ Clear n u := by
  induction a using Admit.rec
    (motive_2 := fun s live ms es u _ => ∀ {n t}, Near n s t → es = [] →
      Hands E t live ms es u ∧ Clear n u)
    (motive_3 := fun s live j k bs ps _ => ∀ {n t}, Near n s t →
      (∀ b ∈ bs, inside n b.2.2) → Branches E t live j k bs ps ∧ ∀ p ∈ ps, Clear n p.2) with
  | @var i s l lt =>
    intro n t h g
    have small : i < n := by simpa [inside] using g
    refine ⟨.var ?_,?_⟩
    · exact List.getElem?_eq_some_iff.mp ((h.names i small).symm.trans (List.getElem?_eq_getElem lt)) |>.choose
    · intro j le; simp [delta,show i ≠ j by omega]
  | univ => intros; exact ⟨.univ,fun _ _ => rfl⟩
  | @pi b s a _ _ _ _ _ asks _ _ ia ib =>
    intro n t h g
    simp only [inside,Bool.and_eq_true] at g
    have eq := placed a h g.1
    rw [sig,h.ctx,eq] at asks
    rw [eq] at ib
    exact ⟨.pi asks (ia h g.1).1 (ib (h.bind _) g.2).1,fun _ _ => rfl⟩
  | @lam b s a _ _ _ _ _ asks _ _ fit ia ib =>
    intro n t h g
    simp only [inside,Bool.and_eq_true] at g
    have eq := placed a h g.1
    rw [sig,h.ctx,eq] at asks
    rw [eq] at ib
    obtain ⟨body,z⟩ := ib (h.bind _) g.2
    refine ⟨.lam asks (ia h g.1).1 body ?_,fun i le => z (i+1) (by omega)⟩
    intro on
    refine ⟨(fit on).1,?_⟩
    intro many i r mem
    by_cases sm : i < n
    · apply (fit on).2 many i r
      simpa only [Scope.frame,List.getElem?_map,h.names i sm] using mem
    · right; unfold tail; rw [z _ (by omega)]; rfl
  | fam f _ _ ih =>
    intro n t h g
    simp [inside] at g
    subst_vars
    exact ⟨.fam (sig ▸ f) (ih h rfl).1 (by intro i _ x e; cases e),fun _ _ => rfl⟩
  | intro f row _ _ ih =>
    intro n t h g
    simp [inside] at g
    subst_vars
    exact ⟨.intro (sig ▸ f) row (ih h rfl).1 (by intro i _ x e; cases e),(ih h rfl).2⟩
  | elim f p bs _ _ _ im ix ib =>
    intro n t h g
    simp only [inside,Bool.and_eq_true] at g
    have branches := ib h (by
      rintro ⟨a,b,c⟩ m
      exact List.all_eq_true.mp g.2 _ (List.mem_map_of_mem (List.of_mem_zip (List.of_mem_zip m).2).2))
    obtain ⟨x,z⟩ := ix h g.1.2
    refine ⟨.elim (sig ▸ f) p bs (im h g.1.1).1 x branches.1,?_⟩
    intro i le; unfold plus; rw [z i le,free branches.2 i le]; rfl
  | nil => exact ⟨.nil,fun _ _ => rfl⟩
  | cons => contradiction
  | empty => exact ⟨.empty,by simp⟩
  | branch br _ _ ia ib =>
    rename_i n t h g
    have arm := ia h (g _ (.head _))
    have rest := ib h (fun b m => g b (.tail _ m))
    exact ⟨.branch br arm.1 rest.1,by simp only [List.forall_mem_cons]; exact ⟨arm.2,rest.2⟩⟩
  | _ => intros; simp_all only [inside,Bool.false_eq_true]

/-- 外側の位置を読まず、外側に請求もしない。二つのスコープの長さは違ってよい。 -/
theorem transfer {m a x} (ok : ItemOK D s ⟨m,a,some x⟩)
    (ctx : s.ctx = t.ctx) (sig : D.sig = E.sig) (ty : inside 0 a) (body : inside 0 x) :
    ItemOK E t ⟨m,a,some x⟩ := by
  have near : Near 0 s t := ⟨ctx,by simp,by simp⟩
  have pa := placed a near ty
  have px := placed x near body
  obtain ⟨type,⟨u,shown⟩,given⟩ := ok
  obtain ⟨types,gives,v,proof,_⟩ := given x rfl
  obtain ⟨admit,clear⟩ := move sig proof near body
  refine ⟨?_,⟨u,(move sig shown near ty).1⟩,?_⟩
  · simpa only [sig,ctx,pa] using type
  · intro y e
    cases e
    refine ⟨?_,?_,v,admit,?_⟩
    · simpa only [sig,ctx,px,pa] using types
    · simpa only [sig,ctx,px] using gives
    · intro _ i _ _ nz
      rw [clear i (Nat.zero_le _)] at nz
      exact False.elim (nz rfl)

#print axioms transfer
end OneContext.Portable

namespace OneContext
open UK2 UK3 Param

variable {D : Fams}

/-- 過去の環境を保持せず、型と本体、族の表だけを残す。 -/
structure ClosedItem where
  sig : Sig
  mode : YutaUsage.Mode
  ty : Expr
  body : Expr
  valid : ∀ (E : Fams) (T : Scope), T.ctx = [] → sig = E.sig →
    ItemOK E T ⟨mode,ty,some body⟩

def Module.closedItem? (a : Module D) : Option ClosedItem := do
  match h : a.items with
  | ⟨m,ty,some x⟩::is =>
    if c : a.scope.ctx = [] ∧ Portable.inside 0 ty ∧ Portable.inside 0 x then
      some ⟨D.sig,m,ty,x,by
        intro E T empty sig
        have b := a.built
        rw [h] at b
        rw [a.eq,h] at c
        cases b with
        | cons _ ok =>
          have nil : (OneContext.scope is).ctx = [] := c.1
          exact Portable.transfer ok (nil.trans empty.symm) sig c.2.1 c.2.2⟩
    else none
  | _ => none

local instance : DecidableEq Expr := UK2.Shared.exprEq
deriving instance DecidableEq for Binder, Field, Row, Family, Decl, Const, Sig

def ClosedItem.use? (c : ClosedItem) (a : Module D) (i : Item) : Option (Module D) := do
  match i with
  | ⟨m,ty,some x⟩ =>
    if h : c.mode = m ∧ c.ty = ty ∧ c.body = x ∧ a.scope.ctx = [] ∧ c.sig = D.sig then
      have ok : ItemOK D a.scope ⟨m,ty,some x⟩ := by
        rw [← h.1,← h.2.1,← h.2.2.1]
        exact c.valid D _ h.2.2.2.1 h.2.2.2.2
      return ⟨⟨m,ty,some x⟩::a.items,a.scope.put m (a.scope.at_ x),by rw [a.eq]; rfl,
        .cons a.built (a.eq ▸ ok),a.known.put (x := a.scope.at_ x) (a := a.scope.at_ ty) (ok.body x rfl).1 ok.type⟩
    else none
  | _ => none

theorem ClosedItem.sound (ok : Ready D.sig) (c : ClosedItem) (a : Module D) (i : Item)
    (h : (c.use? a i).isSome = true) : (a.push ok i).isSome = true := by
  rw [push_iff,← a.eq]
  unfold use? at h
  split at h
  · split at h
    · rename_i e
      rw [← e.1,← e.2.1,← e.2.2.1]
      exact c.valid D _ e.2.2.2.1 e.2.2.2.2
    · contradiction
  · contradiction

#print axioms ClosedItem.sound
end OneContext
