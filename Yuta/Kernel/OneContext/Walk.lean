import Yuta.Kernel.UK2.Sharing
import Yuta.Kernel.OneContext.Module
import Yuta.Kernel.OneContext.Sparse
import Yuta.Kernel.Parameters.Renaming

/-! The checker. One walk over a written term finds its type with the bodies in
their places, and what it pays for the names. It accepts exactly what the rules
accept. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)
open M1.Total (Each reaches nf same StableForm stableOfSettled stableUnique Rule found require thenR yields viaPi viaPair both)
open Via

variable {D : Fams} {S : Scope} {g : Ctx}

local macro "paid" : tactic => `(tactic| first
  | rfl
  | (subst_vars; simp only [Sparse.denAdd,Sparse.denTimes,Sparse.denTail,Sparse.denOne,denSpent]; done)
  | (subst_vars; rfl))

/-! ## Evidence -/

theorem copiesNF {d free a} (sn : SN a) : copies d free (nf a sn) = true ↔ Copyable d free a := by
  obtain ⟨q,s⟩ := reaches sn
  exact ⟨fun c => ⟨_,q,c⟩,fun ⟨_,p,c⟩ => copiesStar c (Param.starOf (p.join.symm.trans q.join) s)⟩

def copyR {d : Sig} {free : Nat → Bool} {a : Expr} (sn : SN a) : Decidable (Copyable d free a) :=
  decidable_of_iff (copies d free (nf a sn) = true) (copiesNF sn)

def asksR (ok : Ready D.sig) (w : Formed D.sig g) (b : Binder) (u : TypeOf D.sig g b.ty) : Decidable (Asks D.sig g b) :=
  if h : (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true then
    match copyR (d := D.sig) (free := marks g) (typeSN ok w u) with
    | .isTrue c => .isTrue fun _ => c
    | .isFalse c => .isFalse fun a => c (a h)
  else .isTrue fun a => absurd a h

def givesR (ok : Ready D.sig) (w : Formed D.sig g) (m : Mode) {x : Expr} (j : Has D.sig g x) : Decidable (Gives D.sig g m x) :=
  if h : m = .copied then
    match copyR (d := D.sig) (free := marks g) (j.elim fun _ j => rawSN ok w j) with
    | .isTrue c => .isTrue fun _ => c
    | .isFalse c => .isFalse fun a => c (a h)
  else .isTrue fun a => absurd a h

/-- The same questions, asked of a term that is already computed. -/
def givesAt (ok : Ready D.sig) (w : Formed D.sig g) (m : Mode) {x y : Expr} (e : x = y) (j : Has D.sig g x) : Decidable (Gives D.sig g m y) :=
  match givesR ok w m j with
  | .isTrue h => .isTrue (e ▸ h)
  | .isFalse h => .isFalse fun z => h (e ▸ z)

def filledR (ok : Ready D.sig) (w : Formed D.sig g) {xs : List Expr} (j : ∀ x ∈ xs, Has D.sig g x) :
    (need : List Nat) → Decidable (Filled D.sig g need xs)
  | [] => .isTrue fun _ m => nomatch m
  | i::is => match filledR ok w j is with
    | .isFalse c => .isFalse fun a => c fun k m => a k (List.mem_cons_of_mem _ m)
    | .isTrue r => match e : xs[i]? with
      | none => .isTrue fun k m x h => by
          rcases List.mem_cons.mp m with rfl | m
          · rw [e] at h; cases h
          · exact r k m x h
      | some x => match copyR (d := D.sig) (free := marks g) ((j x (List.mem_of_getElem? e)).elim fun _ j => rawSN ok w j) with
        | .isTrue c => .isTrue fun k m y h => by
            rcases List.mem_cons.mp m with rfl | m
            · rw [e] at h; cases h; exact c
            · exact r k m y h
        | .isFalse c => .isFalse fun a => c (a i (List.mem_cons_self ..) x e)

def filledAt (ok : Ready D.sig) (w : Formed D.sig g) {xs ys : List Expr} (e : xs = ys) (j : ∀ x ∈ xs, Has D.sig g x) (need : List Nat) :
    Decidable (Filled D.sig g need ys) :=
  match filledR ok w j need with
  | .isTrue h => .isTrue (e ▸ h)
  | .isFalse h => .isFalse fun z => h (e ▸ z)

/-! ## The names -/

mutual
/-- Whether no variable passes the innermost `n` binders. -/
def within (n : Nat) : Expr → Bool
  | .var i => i < n
  | .global _ | .univ _ => true
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => within n a && within (n+1) t
  | .app f x => within n f && within n x
  | .pack a x y => within n a && within n x && within n y
  | .split x m t => within n x && within (n+1) m && within (n+2) t
  | .fam _ xs | .intro _ _ xs => withinAll n xs
  | .elim _ _ m bs x => within n m && withinAll n bs && within n x
def withinAll (n : Nat) : List Expr → Bool
  | [] => true
  | x::xs => within n x && withinAll n xs
end

theorem withinVars (n t) : within n t = testVars (fun d i => i < d) n t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ n,
      withinAll n xs = testList (fun d i => i < d) n xs) generalizing n <;>
    simp [within,withinAll,testVars,testList, *]

theorem withinSame (f : Nat → Nat → Expr) (t : Expr) : ∀ n, within n t = true → mapVars f n t = t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ n, withinAll n xs = true → xs.map (mapVars f n) = xs) with
  | var i => intro n h; simp only [within,decide_eq_true_eq] at h; simp [mapVars,h]
  | nil => intros; rfl
  | cons _ _ a b => rename_i n h; simp_all [withinAll]
  | _ => intro n h; simp_all [within,mapVars]


private theorem withinTest (t : Expr) (n : Nat) :
    (mapVars (fun _ _ => .univ 0) n t == t) = within n t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ n,
      (xs.map (mapVars (fun _ _ => .univ 0) n) == xs) = withinAll n xs) generalizing n with
  | var i => by_cases e : i < n <;> simp [mapVars,within,e]
  | nil => rfl
  | cons x xs h k =>
    apply Bool.eq_iff_iff.mpr
    simp only [withinAll,← h,← k,List.map_cons,Bool.and_eq_true,beq_iff_eq,List.cons.injEq]
  | _ =>
    apply Bool.eq_iff_iff.mpr
    simp only [mapVars,within,Bool.and_eq_true,beq_iff_eq,Expr.pi.injEq,Expr.lam.injEq,
      Expr.sigma.injEq,Expr.app.injEq,Expr.pack.injEq,Expr.split.injEq,Expr.fam.injEq,
      Expr.intro.injEq,Expr.elim.injEq, true_and, and_assoc] <;>
      simp_all only [← beq_iff_eq (α := Expr),← beq_iff_eq (α := List Expr)]

def sharedWithin (n : Nat) (t : Expr) :=
  if UK2.Shared.large t then UK2.Shared.equal (UK2.Shared.vars (fun _ _ => .univ 0) n t) t else within n t

@[csimp] theorem within_eq : @within = @sharedWithin := by
  funext n t; unfold sharedWithin; split
  · rw [UK2.Shared.equal_eq,← UK2.Shared.vars_eq,withinTest]
  · rfl

/-- What a name stands for, or its type. -/
structure Body where
  term : Expr
  /-- Most bodies of a module mention no hole and are the same everywhere. -/
  closed : Bool
  fix : closed = true → within 0 term = true

/-- The body as it was when it was declared, computed when it is first used. The
type alone is asked for when an entry fills a hole: a proof can be far larger. -/
structure Cell where
  /-- How many entries without a body there were. -/
  depth : Nat
  value : Thunk Body
  type : Thunk Body
  /-- Only values need an exact flag. Types may conservatively request a lift. -/
  exactValue : value.get.closed = within 0 value.get.term

def Cell.val (c : Cell) := c.value.get.term
def Cell.ty (c : Cell) := c.type.get.term

theorem closedLift {n t} (h : within 0 t = true) : lift n t = t := withinSame _ t 0 h

def raise (n : Nat) (t : Expr) : Expr := if within 0 t then t else lift n t
theorem raiseIs (n t) : raise n t = lift n t := by
  unfold raise; split
  · rename_i h; exact (closedLift h).symm
  · rfl

def Body.make (x : Expr) : Body := if h : within 0 x = true then ⟨x,true,fun _ => h⟩ else ⟨x,false,fun e => nomatch e⟩
def Cell.make (d : Nat) (x a : Thunk Expr) : Cell := ⟨d,.mk fun _ => .make x.get,.mk fun _ => .make a.get,by
  change (Body.make x.get).closed = within 0 (Body.make x.get).term
  unfold Body.make; split <;> simp_all⟩
theorem Cell.makeIs (d x a) : (make d x a).depth = d ∧ (make d x a).val = x.get ∧ (make d x a).ty = a.get := by
  have h : ∀ x, (Body.make x).term = x := by intro x; unfold Body.make; split <;> rfl
  exact ⟨rfl,h _,h _⟩

/-- A body as this one, where a thunk stands for `x`. -/
def putLazy (s : Sub) (x : Thunk Expr) : Sub
  | 0 => x.get
  | i+1 => s i
theorem putLazyIs (s x) : putLazy s x = OneContext.put s x.get := by funext i; cases i <;> rfl

def Body.at_ (b : Body) (n : Nat) : Expr := if b.closed then b.term else lift n b.term
theorem Body.atIs (b : Body) (n) : b.at_ n = lift n b.term := by
  unfold at_; split
  · rename_i h; exact (closedLift (b.fix h)).symm
  · rfl

/-- The value and the type, among `n` entries without a body. -/
@[inline] def Cell.at_ (c : Cell) (n : Nat) : Expr × Expr := (c.value.get.at_ (n-c.depth),c.type.get.at_ (n-c.depth))
theorem Cell.atIs (c : Cell) (n) : c.at_ n = (lift (n-c.depth) c.val,lift (n-c.depth) c.ty) := by
  unfold at_; rw [Body.atIs,Body.atIs]; rfl

/-- A type for every name. -/
structure Known (D : Fams) (S : Scope) where
  cells : List Cell
  depth : Nat
  length : cells.length = S.names.length
  formed : Formed D.sig S.ctx
  typed : ∀ i c, cells[i]? = some c → c.depth ≤ depth ∧ S.sub i = (c.at_ depth).1 ∧
    Types D.sig S.ctx (c.at_ depth).1 (c.at_ depth).2 ∧ TypeOf D.sig S.ctx (c.at_ depth).2

def Known.empty : Known D {} := ⟨[],0,rfl,.nil,fun _ _ h => by simp at h⟩

def Known.bind (ok : Ready D.sig) (k : Known D S) (b : Binder) (u : TypeOf D.sig S.ctx b.ty) : Known D (S.bind b) where
  cells := ⟨k.depth+1,.pure ⟨.var 0,false,fun e => nomatch e⟩,.pure ⟨raise 1 b.ty,false,fun e => nomatch e⟩,rfl⟩::k.cells
  depth := k.depth+1
  length := by simp [Scope.bind,k.length]
  formed := formedOn k.formed u
  typed := by
    intro i c h
    cases i with
    | zero =>
      cases h
      have := lookupType ok (formedOn k.formed u) (i := 0) (b := b) rfl
      simp only [Cell.atIs,Nat.sub_self,lift_zero,raiseIs]
      exact ⟨Nat.le_refl _,rfl,.var (i := 0) (b := b) rfl,this⟩
    | succ i =>
      obtain ⟨le,e,j,⟨_,t⟩⟩ := k.typed i c h
      have up1 : ∀ x, lift (k.depth+1-c.depth) x = lift 1 (lift (k.depth-c.depth) x) := fun x => by
        rw [lift_add]; congr 1; omega
      have t := Param.weaken ok.tidy t b
      rw [show ∀ l, lift 1 (.univ l) = .univ l from fun l => by simp [lift,mapVars]] at t
      have j := weaken ok.tidy j b
      simp only [Cell.atIs,up1] at e j t ⊢
      exact ⟨by omega,by rw [← e]; rfl,j,⟨_,t⟩⟩

/-- A body typed in the empty context is already known to be closed.
Do not traverse the expansion of all earlier declarations to rediscover it. -/
private theorem closedOfTyped {d x a} (j : Types d [] x a) : within 0 x = true := by
  rw [← withinTest, beq_iff_eq]
  have e : (fun (_ _ : Nat) => Expr.univ 0) = atDepth (fun _ => .univ 0) := by funext; simp [atDepth,lift,mapVars]
  rw [e]; exact typedFixed j _ (by simp)

/-- A diagnostic hole leaves a nonempty context. An expanded body may
occur at many different depths, so cache the least depth it needs. -/
private def required : Expr → Nat
  | .var i => i+1
  | .global _ | .univ _ => 0
  | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => max (required a) (required t - 1)
  | .app f x => max (required f) (required x)
  | .pack a x y => max (required a) (max (required x) (required y))
  | .split x m t => max (required x) (max (required m - 1) (required t - 2))
  | .fam _ xs | .intro _ _ xs => (xs.map required).foldr max 0
  | .elim _ _ m bs x => max (required m) (max ((bs.map required).foldr max 0) (required x))

private theorem required_le (x : Expr) (n : Nat) : required x ≤ n ↔ within n x = true := by
  have le : ∀ a b c : Nat, max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by intros; omega
  induction x using Expr.rec (motive_2 := fun xs => ∀ n,
    (xs.map required).foldr max 0 ≤ n ↔ withinAll n xs = true) generalizing n with
  | var i => simp [required,within]; omega
  | _ => simp [required,within,withinAll,le,Nat.sub_le_iff_le_add,and_assoc, *]

open Shared in
private def measureBody : Nat → (t : Expr) →
    StateM (Shared.Table (β := fun _ => Nat) required) (Result (required t))
  | 0,t => pure ⟨required t,rfl⟩
  | fuel+1,t => cache (f := required) t 0 t exprEq (do
    let visit := fun e => Subtype.val <$> measureBody fuel e
    match t with
    | .var i => return i+1
    | .global _ | .univ _ => return 0
    | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => return max (← visit a) ((← visit t) - 1)
    | .app f x => return max (← visit f) (← visit x)
    | .pack a x y => return max (← visit a) (max (← visit x) (← visit y))
    | .split x m t => return max (← visit x) (max ((← visit m) - 1) ((← visit t) - 2))
    | .fam _ xs | .intro _ _ xs => return (← xs.mapM visit).foldr max 0
    | .elim _ _ m bs x => return max (← visit m) (max ((← bs.mapM visit).foldr max 0) (← visit x)))
    (by cases t <;> simp only [required,valBind,valPure,valMap,valList,resultEq])

open IdleTest in
private def closedBody (x : Expr) :=
  match visit (fun d i => i < d) 0 budget x with
  | .done _ b => b
  | .exhausted => (Shared.value (measureBody limit x)).val == 0

open IdleTest in
private theorem closedBody_eq (x) : closedBody x = within 0 x := by
  have v := visit_ok (fun d i => i < d) 0 budget x
  unfold closedBody
  split
  · rename_i h; rw [h] at v; exact v.2.2.trans (withinVars ..).symm
  · rw [Shared.resultEq]
    exact Bool.eq_iff_iff.mpr (by simp [← required_le])

private def Body.checked (x : Expr) : Body :=
  ⟨x,closedBody x,fun h => (closedBody_eq x).symm.trans h⟩

private def Cell.checked (n : Nat) (x a : Thunk Expr) (_j : Types D.sig g x.get a.get) :=
  Cell.make n x a

private def Cell.typed (n : Nat) (x a : Thunk Expr) (j : Types D.sig g x.get a.get) : Cell :=
  if h : g = [] then
    ⟨n,.mk fun _ => ⟨x.get,true,fun _ => closedOfTyped (d := D.sig) (a := a.get) (h ▸ j)⟩,.mk fun _ => .make a.get,
      (closedOfTyped (d := D.sig) (x := x.get) (a := a.get) (h ▸ j)).symm⟩
  else ⟨n,.mk fun _ => Body.checked x.get,.mk fun _ => .make a.get,closedBody_eq x.get⟩

@[csimp] theorem Cell.checked_eq : @Cell.checked = @Cell.typed := by
  funext D g n x a j
  unfold checked typed
  split
  · subst g
    unfold make
    congr 1
    apply Thunk.ext
    change Body.make x.get = _
    simp [Body.make,closedOfTyped j]; rfl
  · unfold make
    congr 1
    apply Thunk.ext
    change Body.make x.get = Body.checked x.get
    unfold Body.make Body.checked
    simp only [closedBody_eq x.get]
    split <;> simp_all

/-- As `Scope.put`, for a body that nobody may ever look at. -/
def Known.putLazy (k : Known D S) {m : Mode} {x a : Thunk Expr} (j : Types D.sig S.ctx x.get a.get) (u : TypeOf D.sig S.ctx a.get) :
    Known D ⟨m::S.names,S.ctx,OneContext.putLazy S.sub x⟩ where
  cells := .checked k.depth x a j::k.cells
  depth := k.depth
  length := by simp [k.length]
  formed := k.formed
  typed := by
    intro i c h
    cases i with
    | zero =>
      cases h
      obtain ⟨p,q,r⟩ := Cell.makeIs k.depth x a
      simp only [Cell.checked,Cell.atIs,p,q,r,Nat.sub_self,lift_zero]
      exact ⟨Nat.le_refl _,rfl,j,u⟩
    | succ i => exact k.typed i c h

def Known.put (k : Known D S) {m : Mode} {x a : Expr} (j : Types D.sig S.ctx x a) (u : TypeOf D.sig S.ctx a) : Known D (S.put m x) :=
  have e : (⟨m::S.names,S.ctx,OneContext.putLazy S.sub (.pure x)⟩ : Scope) = S.put m x := by rw [putLazyIs]; rfl
  e ▸ k.putLazy (x := .pure x) (a := .pure a) j u

/-! ## Bodies in their places, with every body renumbered at most once -/

/-- The cells say what `s` says, among `n` entries without a body. -/
def Reads (s : Sub) (cells : List Cell) (n : Nat) : Prop := ∀ i c, cells[i]? = some c → c.depth ≤ n ∧ s i = lift (n-c.depth) c.val

def Cell.fresh (n : Nat) : Cell := ⟨n+1,.pure ⟨.var 0,false,fun e => nomatch e⟩,.pure ⟨.univ 0,false,fun e => nomatch e⟩,rfl⟩

theorem Reads.bind {s cells n} (h : Reads s cells n) : Reads (up s) (.fresh n::cells) (n+1) := by
  intro i c e
  cases i with
  | zero => cases e; simp only [Cell.fresh,Nat.sub_self,lift_zero]; exact ⟨Nat.le_refl _,rfl⟩
  | succ i =>
    obtain ⟨l,e⟩ := h i c e
    exact ⟨by omega,by simp only [up]; rw [e,lift_add]; congr 1; omega⟩
theorem Reads.put {s cells n x a} (h : Reads s cells n) : Reads (OneContext.put s x.get) (.make n x a::cells) n := by
  intro i c e
  cases i with
  | zero =>
    cases e
    obtain ⟨p,q,_⟩ := Cell.makeIs n x a
    rw [p,q,Nat.sub_self,lift_zero]; exact ⟨Nat.le_refl _,rfl⟩
  | succ i => exact h i c e

mutual
def placeFrom (s : Sub) (cells : List Cell) (n : Nat) : Expr → Expr
  | .var i => match cells[i]? with
    | some c => (c.at_ n).1
    | none => s i
  | .global k => .global k
  | .univ l => .univ l
  | .pi k b a e => .pi k b (placeFrom s cells n a) (placeFrom (up s) (.fresh n::cells) (n+1) e)
  | .lam k b a e => .lam k b (placeFrom s cells n a) (placeFrom (up s) (.fresh n::cells) (n+1) e)
  | .sigma b c a e => .sigma b c (placeFrom s cells n a) (placeFrom (up s) (.fresh n::cells) (n+1) e)
  | .app (.lam _ _ _ e) x => let x := placeFrom s cells n x; placeFrom (put s x) (.make n (.pure x) (.pure (.univ 0))::cells) n e
  | .app f x => .app (placeFrom s cells n f) (placeFrom s cells n x)
  | .pack a x y => .pack (placeFrom s cells n a) (placeFrom s cells n x) (placeFrom s cells n y)
  | .split x m t => .split (placeFrom s cells n x) (placeFrom (up s) (.fresh n::cells) (n+1) m)
      (placeFrom (up (up s)) (.fresh (n+1)::.fresh n::cells) (n+2) t)
  | .fam k xs => .fam k (placeEach s cells n xs)
  | .intro k j xs => .intro k j (placeEach s cells n xs)
  | .elim k p m bs x => .elim k p (placeFrom s cells n m) (placeEach s cells n bs) (placeFrom s cells n x)
def placeEach (s : Sub) (cells : List Cell) (n : Nat) : List Expr → List Expr
  | [] => []
  | x::xs => placeFrom s cells n x::placeEach s cells n xs
end

theorem placeFromIs (s : Sub) (t : Expr) : ∀ cells n, Reads s cells n → placeFrom s cells n t = place s t := by
  induction s, t using place.induct (motive_2 := fun s xs => ∀ cells n, Reads s cells n → placeEach s cells n xs = placeAll s xs) with
  | case1 s i =>
    intro cells n h
    rw [placeFrom,place]
    split
    · rename_i c e; rw [Cell.atIs,(h i c e).2]
    · rfl
  | case2 | case3 => intros; rw [placeFrom,place]
  | case4 s k b a e x y | case5 s k b a e x y | case6 s k b a e x y => intro _ _ h; rw [placeFrom,place,x _ _ h,y _ _ h.bind]
  | case7 s _ _ _ e x a b => intro _ _ h; rw [placeFrom,place]; simp only; rw [a _ _ h]; exact b _ _ (h.put (x := .pure _))
  | case8 s f x no a b => intro _ _ h; rw [placeFrom,place,a _ _ h,b _ _ h] <;> exact no
  | case9 s a x y p q r => intro _ _ h; rw [placeFrom,place,p _ _ h,q _ _ h,r _ _ h]
  | case10 s x m t p q r => intro _ _ h; rw [placeFrom,place,p _ _ h,q _ _ h.bind,r _ _ h.bind.bind]
  | case11 s k xs p | case12 s k j xs p => intro _ _ h; rw [placeFrom,place,p _ _ h]
  | case13 s k p m bs x a b c => intro _ _ h; rw [placeFrom,place,a _ _ h,b _ _ h,c _ _ h]
  | case14 => intros; rw [placeEach,placeAll]
  | case15 s x xs p q => rename_i h; rw [placeEach,placeAll,p _ _ h,q _ _ h]


namespace DAG
private def pairs : Nat → Expr → Bool
  | 0, _ => true
  | n+1, .sigma _ _ _ t => pairs n t
  | _, _ => false

/-- Follow the projection to its motive. Checking pays off for shorter
groups than sharing the whole result of a substitution. -/
private def projection (width : Nat) : Expr → Bool
  | .lam _ _ _ e | .app e _ | .split e _ _ | .elim _ _ e _ _ => projection width e
  | t => pairs width t

def group := projection 2
def longGroup := projection 8

end DAG

namespace Placing
open UK2.Shared
variable (s : Sub) (cs : List Cell) (n : Nat)

abbrev Store := UK2.Shared.Table (β := fun _ => Expr) (placeFrom s cs n)
private theorem fields (xs) : xs.map (placeFrom s cs n) = placeEach s cs n xs := by
  induction xs <;> simp [placeEach, *]

def visit : (fuel : Nat) → (t : Expr) → StateM (Store s cs n) (Result (placeFrom s cs n t))
  | 0,t => pure ⟨placeFrom s cs n t,rfl⟩
  | fuel+1,t => cache (f := placeFrom s cs n) t 0 t exprEq (do
    let sub := fun x => Subtype.val <$> visit fuel x
    match t with
    | .fam k xs => return .fam k (← xs.mapM sub)
    | .intro k i xs => return .intro k i (← xs.mapM sub)
    | .pack a x y => return .pack (← sub a) (← sub x) (← sub y)
    | .elim k p m bs x => return .elim k p (← sub m) (← bs.mapM sub) (← sub x)
    | _ => return placeFrom s cs n t)
    (by
      cases t <;> simp only [valBind,valPure,valMap,valList,resultEq] <;> try rfl
      all_goals rw [placeFrom]; try simp only [fields])

def run : (s : Sub) → (cs : List Cell) → (n : Nat) → (t : Expr) → Result (placeFrom s cs n t)
  | s,cs,n,.lam k b a t =>
    let v := run (up s) (.fresh n::cs) (n+1) t
    ⟨.lam k b (placeFrom s cs n a) v.val,by rw [v.property,placeFrom]⟩
  | s,cs,n,.pi k b a t =>
    let v := run (up s) (.fresh n::cs) (n+1) t
    ⟨.pi k b (placeFrom s cs n a) v.val,by rw [v.property,placeFrom]⟩
  | s,cs,n,t => value (visit s cs n limit t)

/-- Both linked entries and rereading keep the placed body in a thunk.
Merge projection prefixes again after substitution and reduction. -/
def shared (t : Expr) :=
  if large t then (run s cs n t).val
  else
    let x := placeFrom s cs n t
    if DAG.longGroup t then ShareCommon.shareCommon' x else x

@[csimp] theorem shared_eq : @placeFrom = @shared := by
  funext s cs n t
  unfold shared
  split
  · exact (run s cs n t).property.symm
  · dsimp only; split <;> rfl
end Placing

def Known.place (k : Known D S) (t : Expr) : Expr := placeFrom S.sub k.cells k.depth t
theorem Known.placeIs (k : Known D S) (t : Expr) : k.place t = S.at_ t :=
  placeFromIs _ _ _ _ fun i c e => by
    obtain ⟨l,h,_⟩ := k.typed i c e
    exact ⟨l,by rw [h,Cell.atIs]⟩

/-! ## What a term needs of its parts -/

def Fine (D : Fams) (S : Scope) (t : Expr) := Has D.sig S.ctx (S.at_ t) ∧ ∃ live u, Admit D S live t u

theorem finePi {k b a e} (h : Fine D S (.pi k b a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    TypeOf D.sig (S.bind ⟨b,S.at_ a⟩).ctx ((S.bind ⟨b,S.at_ a⟩).at_ e) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atPi] at j
  obtain ⟨⟨l,u⟩,⟨r,v⟩⟩ := needs j
  cases h with
  | pi _ x y => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,⟨r,v⟩,⟨_,v⟩,_,_,y⟩

theorem fineSigma {b c a e} (h : Fine D S (.sigma b c a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    TypeOf D.sig (S.bind ⟨b,S.at_ a⟩).ctx ((S.bind ⟨b,S.at_ a⟩).at_ e) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atSigma] at j
  obtain ⟨⟨l,u⟩,⟨r,v⟩⟩ := needs j
  cases h with
  | sigma _ _ x y => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,⟨r,v⟩,⟨_,v⟩,_,_,y⟩

theorem fineLam {k b a e} (h : Fine D S (.lam k b a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atLam] at j
  obtain ⟨⟨l,u⟩,v⟩ := needs j
  cases h with
  | lam _ x y _ => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,v,_,_,y⟩

theorem fineRedex {k b a e x} (h : Fine D S (.app (.lam k b a e) x)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    (Types D.sig S.ctx (S.at_ x) (S.at_ a) ∧ Fine D S x) ∧ Fine D (S.put b (S.at_ x)) e := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atRedex] at j
  cases h with
  | redex _ u v _ p q r _ => exact ⟨⟨u,⟨_,u.choose_spec⟩,_,_,p⟩,⟨v,⟨_,v⟩,_,_,q⟩,j,_,_,r⟩
  | app no => cases no

theorem fineApp {f x} (no : IsLambda f = false) (h : Fine D S (.app f x)) : Fine D S f ∧ Fine D S x := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atApp no] at j
  obtain ⟨_,_,_,_,p,q⟩ := needs j
  cases h with
  | redex => cases no
  | app _ _ x y _ => exact ⟨⟨⟨_,p⟩,_,_,x⟩,⟨_,q⟩,_,_,y⟩

theorem finePack {a x y} (h : Fine D S (.pack a x y)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧ Fine D S x ∧ Fine D S y := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atPack] at j
  obtain ⟨⟨l,i⟩,_,_,_,_,_,p,q⟩ := packNeeds j
  cases h with
  | pack _ a x y _ _ => exact ⟨⟨⟨l,i⟩,⟨_,i⟩,_,_,a⟩,⟨⟨_,p⟩,_,_,x⟩,⟨_,q⟩,_,_,y⟩

theorem pairSame {b c A B C E} (e : Join A C) (r : Join B E) : ∀ (i : Nat) (z : Binder), (⟨c,B⟩::⟨b,A⟩::g : Ctx)[i]? = some z →
    ∃ z' : Binder, (⟨c,E⟩::⟨b,C⟩::g : Ctx)[i]? = some z' ∧ z'.mode = z.mode ∧ Join (lift (i+1) z'.ty) (lift (i+1) z.ty)
  | 0,_,h => by cases h; exact ⟨_,rfl,rfl,r.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | 1,_,h => by cases h; exact ⟨_,rfl,rfl,e.symm.map (lift 2) (fun h => h.shifted 2)⟩
  | i+2,z,h => ⟨z,h,rfl,.refl _⟩

theorem oneSame {m A B} (e : Join A B) : ∀ (i : Nat) (z : Binder), (⟨m,A⟩::g : Ctx)[i]? = some z →
    ∃ z' : Binder, (⟨m,B⟩::g : Ctx)[i]? = some z' ∧ z'.mode = z.mode ∧ Join (lift (i+1) z'.ty) (lift (i+1) z.ty)
  | 0,_,h => by cases h; exact ⟨_,rfl,rfl,e.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | i+1,z,h => ⟨z,h,rfl,.refl _⟩

/-- The rule for `split`, at the one pair type that the checker computes. -/
theorem splitAt (ok : Ready D.sig) (w : Formed D.sig S.ctx) {x m t b c A B live u} (j : Types D.sig S.ctx (S.at_ x) (.sigma b c A B))
    (ty : TypeOf D.sig S.ctx (.sigma b c A B)) (h : Has D.sig S.ctx (S.at_ (.split x m t))) (a : Admit D S live (.split x m t) u) :
    ∃ v p q, Admit D S live x v ∧ Admit D (S.bind (.index (.sigma b c A B))) false m p ∧ Admit D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) live t q ∧
      (live = true → Fits b (q 1) ∧ Fits c (q 0)) ∧ u = plus v (tail (tail q)) := by
  cases a with
  | @split b' c' a e _ _ _ _ _ _ _ _ f ty' x y z close =>
    have e' := Param.typeUnique f j
    obtain ⟨rfl,rfl,l,r⟩ := e'.sigma
    rw [atSplit (.index (.sigma b' c' a e)) ⟨b',a⟩ ⟨c',e⟩] at h
    obtain ⟨⟨_,n⟩,z'⟩ := splitNeeds ok f h
    exact ⟨_,_,_,x,y.retype ok ⟨_,n⟩ (formedOn w (b := .index _) ty) (oneSame e'),z.retype ok ⟨_,z'⟩ (pairScope w ty) (pairSame l r),close,rfl⟩

theorem fineSplit (ok : Ready D.sig) (w : Formed D.sig S.ctx) {x m t} (h : Fine D S (.split x m t)) :
    Fine D S x ∧ (∃ b c A B, Types D.sig S.ctx (S.at_ x) (.sigma b c A B)) ∧ ∀ {b c A B}, Types D.sig S.ctx (S.at_ x) (.sigma b c A B) →
      TypeOf D.sig S.ctx (.sigma b c A B) → (TypeOf D.sig (S.bind (.index (.sigma b c A B))).ctx ((S.bind (.index (.sigma b c A B))).at_ m) ∧
        Fine D (S.bind (.index (.sigma b c A B))) m) ∧ Fine D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t := by
  obtain ⟨j,_,_,a⟩ := h
  refine ⟨?_,?_,fun {b c A B} f ty => ?_⟩
  · cases a with | split f _ x _ _ _ => exact ⟨⟨_,f⟩,_,_,x⟩
  · cases a with | split f _ x _ _ _ => exact ⟨_,_,_,_,f⟩
  · obtain ⟨_,_,_,_,y,z,_⟩ := splitAt ok w f ty j a
    rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩] at j
    obtain ⟨⟨l,n⟩,z'⟩ := splitNeeds ok f j
    exact ⟨⟨⟨l,n⟩,⟨_,n⟩,_,_,y⟩,⟨_,z'⟩,_,_,z⟩

theorem handsEach {live ms xs u} (h : Hands D S live ms xs u) : ∀ x ∈ xs, ∃ live u, Admit D S live x u := by
  induction xs generalizing ms u with
  | nil => simp
  | cons x xs ih =>
    cases h with
    | cons a _ r => exact List.forall_mem_cons.mpr ⟨⟨_,_,a⟩,ih r⟩

theorem branchesEach {live n k cs ps} (h : Branches D S live n k cs ps) : ∀ c ∈ cs, ∃ live u, Admit D S live c.2.2 u := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases h with
    | branch _ a r => exact List.forall_mem_cons.mpr ⟨⟨_,_,a⟩,ih r⟩

theorem fineFam {k xs} (h : Fine D S (.fam k xs)) : ∀ x ∈ xs, Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atFam] at j
  obtain ⟨_,_,i⟩ := declNeeds j
  cases h with | fam _ a _ => exact fun x m => ⟨allMap (instHas i) x m,handsEach a x m⟩

theorem fineIntro {k n xs} (h : Fine D S (.intro k n xs)) : ∀ x ∈ xs, Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atIntro] at j
  obtain ⟨_,_,_,_,i⟩ := declNeeds j
  cases h with | intro _ _ a _ => exact fun x m => ⟨allMap (instHas i) x m,handsEach a x m⟩

theorem fineElim {k p m bs x} (h : Fine D S (.elim k p m bs x)) : Fine D S m ∧ (∀ b ∈ bs, Fine D S b) ∧ Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atElim] at j
  obtain ⟨_,_,_,_,lp,lb,s,_,_,n,i⟩ := declNeeds j
  cases h with
  | elim f lp' lb' a c r =>
    refine ⟨⟨⟨_,n⟩,_,_,a⟩,fun b mem => ⟨allMap (armsAll lp lb i) b mem,?_⟩,⟨_,s⟩,_,_,c⟩
    obtain ⟨i',lt,rfl⟩ := List.getElem_of_mem mem
    exact branchesEach r _ (List.mem_of_getElem? (zipAt (i := i') (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))

/-! ## What a walk finds -/

/-- `out` is the term with every body in its place. It is typed once. The demand
depends on `live`, which the type of an enclosing head may decide, so it waits
for that. -/
structure Good (D : Fams) (S : Scope) (t : Expr) where
  out : Expr
  eq : out = S.at_ t
  ty : Expr
  typed : Types D.sig S.ctx out ty
  formed : TypeOf D.sig S.ctx ty
  use : (live : Bool) → Paid (Admit D S live t)

inductive Walk (D : Fams) (S : Scope) (t : Expr) where
  | yes (g : Good D S t)
  | no (bad : ¬ Fine D S t)

def Good.ans {t} (r : Good D S t) : Answer D.sig S.ctx r.out := .yes r.ty r.typed r.formed
theorem Good.has {t} (r : Good D S t) : Has D.sig S.ctx (S.at_ t) := ⟨r.ty,r.eq ▸ r.typed⟩

def finish {t out : Expr} (eq : out = S.at_ t) (ans : Answer D.sig S.ctx out) (use : Has D.sig S.ctx out → (live : Bool) → Paid (Admit D S live t)) :
    Walk D S t := match ans with
  | .no bad => .no fun h => bad (eq ▸ h.1)
  | .yes a j u => .yes ⟨out,eq,a,j,u,use ⟨a,j⟩⟩

/-- The walk of a type. -/
inductive Sorted (D : Fams) (S : Scope) (a : Expr) where
  | yes (g : Good D S a) (ty : TypeOf D.sig S.ctx (S.at_ a)) (l : Nat) (typed : Types D.sig S.ctx g.out (.univ l))
  | no (bad : ¬ (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a))

def Walk.sorted (ok : Ready D.sig) (w : Formed D.sig S.ctx) {a : Expr} : Walk D S a → Sorted D S a
  | .no bad => .no fun h => bad h.2
  | .yes g => match asSort ok w g.ans with
    | .yes l j => .yes g ⟨l,g.eq ▸ j⟩ l j
    | .no bad => .no fun h => bad (g.eq ▸ h.1)

/-! ## Heads -/

theorem headPi (ok : Ready D.sig) (w : Formed D.sig g) {f ty k b a e} (j : Types D.sig g f ty) (u : TypeOf D.sig g ty)
    (p : Types D.sig g f (.pi k b a e)) : ∃ a' e', Head D.sig g f (.pi k b a' e') := by
  obtain ⟨r,n⟩ := reaches (typeSN ok w u)
  obtain ⟨_,l,z⟩ := r.join.symm.trans (Param.typeUnique j p)
  obtain ⟨C,E,e,_,_⟩ := z.pi
  have h := (Star.stable l n).trans e
  exact ⟨C,E,w,h ▸ j.conv r.join,h ▸ stableOfSettled n⟩

theorem normalSigma (ok : Ready D.sig) (w : Formed D.sig g) {s b c l r} (u : TypeOf D.sig g s) (p : Join s (.sigma b c l r)) :
    ∃ l' r', Normal D.sig g s (.sigma b c l' r') := by
  obtain ⟨q,n⟩ := reaches (typeSN ok w u)
  obtain ⟨_,x,z⟩ := q.join.symm.trans p
  obtain ⟨C,E,e,_,_⟩ := z.sigma
  have h := (Star.stable x n).trans e
  exact ⟨C,E,w,u,h ▸ q,h ▸ stableOfSettled n⟩

/-! ## One step of the walk for each form of a term -/

section
variable (ok : Ready D.sig) (w : Formed D.sig S.ctx)
include ok w

def appW {f x : Expr} (no : IsLambda f = false) : Walk D S f → Walk D S x → Walk D S (.app f x)
  | .no bad,_ => .no fun h => bad (fineApp no h).1
  | _,.no bad => .no fun h => bad (fineApp no h).2
  | .yes f',.yes x' => finish (out := .app f'.out x'.out) (by rw [atApp no,f'.eq,x'.eq]) (settle ok w (applyChecked ok w f'.ans x'.ans)) fun _ live =>
      recast (piR (headR ok w f'.ans) fun b => seq (f'.use live) fun u' u _ => seq (x'.use (live && b.consumes)) fun v' v _ =>
        guardR (givesAt ok w b x'.eq ⟨_,x'.typed⟩) fun _ => done (x := plus u (times b.weight v)) (u'.add (v'.times b.weight)) (by paid)) (by
        intro z
        constructor
        · intro h
          obtain ⟨k,b,a,e,⟨_,j,_⟩,u,p,v,q,g,r⟩ := M1.Total.viaPi_inv h
          unfold yields at r; subst r
          exact .app no (f'.eq ▸ j) p q g
        · intro h
          cases h with
          | redex => cases no
          | app _ j p q g =>
            obtain ⟨_,_,hd⟩ := headPi ok w f'.typed f'.formed (f'.eq ▸ j)
            exact ⟨_,hd,_,p,_,q,g,rfl⟩)

def packW {a x y : Expr} : Sorted D S a → Walk D S x → Walk D S y → Walk D S (.pack a x y)
  | .no bad,_,_ => .no fun h => bad (finePack h).1
  | _,.no bad,_ => .no fun h => bad (finePack h).2.1
  | _,_,.no bad => .no fun h => bad (finePack h).2.2
  | .yes a' ty l j,.yes x',.yes y' => finish (out := .pack a'.out x'.out y'.out) (by rw [atPack,a'.eq,x'.eq,y'.eq])
      (packChecked ok w (.yes l j) x'.ans y'.ans) fun _ live =>
      recast (pairR (normalR ok w ⟨l,j⟩) fun b c _ _ => seq (a'.use false) fun _ _ _ => seq (x'.use (live && b.consumes)) fun u' u _ =>
        seq (y'.use (live && c.consumes)) fun v' v _ => guardR (givesAt ok w b x'.eq ⟨_,x'.typed⟩) fun _ => guardR (givesAt ok w c y'.eq ⟨_,y'.typed⟩) fun _ =>
        done (x := plus (times b.weight u) (times c.weight v)) ((u'.times b.weight).add (v'.times c.weight)) (by paid)) (by
        intro z
        constructor
        · intro h
          obtain ⟨b,c,_,_,⟨_,_,r,_⟩,_,p,u,q,v,s,g,g',e⟩ := M1.Total.viaPair_inv h
          unfold yields at e; subst e
          exact .pack (a'.eq ▸ r.join) p q s g g'
        · intro h
          cases h with
          | pack r p q s g g' =>
            obtain ⟨_,_,n⟩ := normalSigma ok w ⟨l,j⟩ (a'.eq ▸ r)
            exact ⟨_,n,_,p,_,q,_,s,g,g',rfl⟩)

omit ok w in
def univW (l : Nat) : Walk D S (.univ l) :=
  .yes ⟨.univ l,by unfold Scope.at_; rw [place],.univ (l+1),.univ,⟨_,.univ⟩,fun live => recast (done (x := zero) .none (by paid)) fun z =>
    ⟨fun e => by unfold yields at e; subst e; exact .univ,fun h => by cases h; rfl⟩⟩

omit ok w in
def varW (k : Known D S) (i : Nat) : Walk D S (.var i) := match e : k.cells[i]? with
  | some c =>
    have t := k.typed i c e
    have l : i < S.names.length := k.length ▸ (List.getElem?_eq_some_iff.mp e).choose
    let p := c.at_ k.depth
    .yes ⟨p.1,by unfold Scope.at_; rw [place]; exact t.2.1.symm,p.2,t.2.2.1,t.2.2.2,fun live => recast (done (x := delta i) (.one i) (by paid)) fun z =>
      ⟨fun e => by unfold yields at e; subst e; exact .var l,fun h => by cases h; rfl⟩⟩
  | none => .no fun ⟨_,_,_,h⟩ => by
    cases h with | var h => rw [List.getElem?_eq_none_iff,k.length] at e; omega

/- `A` is `S.at_ a`, already computed: the walk never puts the bodies in place again. -/
def piW {k b a e A} (eq : A = S.at_ a) (ty : TypeOf D.sig S.ctx A) (l : Nat) (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a)) : Sorted D (S.bind ⟨b,A⟩) e → Walk D S (.pi k b a e)
  | .no bad => .no fun h => bad (by subst eq; exact (finePi h).2)
  | .yes e' te r j' => .yes ⟨.pi k b A e'.out,by subst eq; rw [atPi,e'.eq],.univ (max l r),.pi j j',⟨_,.univ⟩,fun _ =>
      recast (guardR (asksR ok w ⟨b,A⟩ ty) fun _ => seq (use false) fun _ _ _ => seq (e'.use false) fun _ _ _ => done (x := zero) .none (by paid)) (by
        subst eq
        exact fun z => ⟨fun ⟨q,_,p,_,p',e⟩ => by unfold yields at e; subst e; exact .pi q p p',fun h => by cases h with | pi q p p' => exact ⟨q,_,p,_,p',rfl⟩⟩)⟩

def sigmaW {b c a e A} (eq : A = S.at_ a) (ty : TypeOf D.sig S.ctx A) (l : Nat) (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a)) : Sorted D (S.bind ⟨b,A⟩) e → Walk D S (.sigma b c a e)
  | .no bad => .no fun h => bad (by subst eq; exact (fineSigma h).2)
  | .yes e' te r j' => .yes ⟨.sigma b c A e'.out,by subst eq; rw [atSigma,e'.eq],.univ (max l r),.sigma j j',⟨_,.univ⟩,fun _ =>
      recast (guardR (asksR ok w ⟨b,A⟩ ty) fun _ => guardR (asksR ok (g := ⟨b,A⟩::S.ctx) (formedOn w ty) ⟨c,e'.out⟩ ⟨_,j'⟩) fun _ =>
        seq (use false) fun _ _ _ => seq (e'.use false) fun _ _ _ => done (x := zero) .none (by paid)) (by
        have o := e'.eq
        generalize e'.out = E at o ⊢
        subst eq o
        exact fun z => ⟨fun ⟨q,q',_,p,_,p',e⟩ => by unfold yields at e; subst e; exact .sigma q q' p p',
         fun h => by cases h with | sigma q q' p p' => exact ⟨q,q',_,p,_,p',rfl⟩⟩)⟩

def whenR {p q : Prop} [Decidable p] (d : p → Decidable q) : Decidable (p → q) :=
  if h : p then match d h with
    | .isTrue y => .isTrue fun _ => y
    | .isFalse n => .isFalse fun f => n (f h)
  else .isTrue fun x => absurd x h

/-- Sparse demands only need the modes at the positions they mention. -/
private def frameEach (S : Scope) (s : Sparse) {P : Mode → Count → Prop}
    (dec : ∀ m d, Decidable (P m d)) :
    Decidable (∀ i b, S.frame[i]? = some b → (s.den i).get 0 ≠ 0 → P b.mode (s.den i)) :=
  @decidable_of_iff _ (∀ i, (s.den i).get 0 ≠ 0 → ∀ b, S.frame[i]? = some b → P b.mode (s.den i))
    ⟨fun h i b e n => h i n b e,fun h i n b e => h i b e n⟩
    (s.allR (P := fun i d => ∀ b, S.frame[i]? = some b → P b.mode d) fun i d => by
      rw [Scope.frame,List.getElem?_map]
      match S.names[i]? with
      | none => exact .isTrue fun _ h => nomatch h
      | some m =>
        match dec m d with
        | .isTrue h => exact .isTrue fun _ k => by cases k; exact h
        | .isFalse h => exact .isFalse fun k => h (k _ rfl))

private def sparseCapture (S : Scope) (s : Sparse) : Decidable (Capture S.frame s.den) :=
  @decidable_of_iff _ _ ⟨fun h i b e => (Decidable.em ((s.den i).get 0 = 0)).elim .inr fun n => .inl (h i b e n),
    fun h i b e n => (h i b e).resolve_right n⟩
    (frameEach S s (P := fun m _ => m.weight.get 0 = .many) fun _ _ => inferInstance)

omit ok w in
theorem frameCapture_eq (S s) : captureR S.frame s = sparseCapture S s := Subsingleton.elim ..

def closeR (live : Bool) (S : Scope) (k : Calls) (b : Mode) (s : Sparse) (v : Uses) (e : v = s.den) :
    Decidable (live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))) :=
  whenR fun _ => both (by subst e; infer_instance) fun _ => whenR fun _ => by
    subst e; exact Sparse.denTail s ▸ sparseCapture S s.tail

def lamW {k b a e A} (eq : A = S.at_ a) (ty : TypeOf D.sig S.ctx A) (l : Nat) (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a)) : Walk D (S.bind ⟨b,A⟩) e → Walk D S (.lam k b a e)
  | .no bad => .no fun h => bad (by subst eq; exact (fineLam h).2)
  | .yes e' => .yes ⟨.lam k b A e'.out,by subst eq; rw [atLam,e'.eq],.pi k b A e'.ty,.lam j e'.typed,
      (by obtain ⟨_,this⟩ := e'.formed; exact ⟨_,.pi j this⟩),fun live =>
      recast (guardR (asksR ok w ⟨b,A⟩ ty) fun _ => seq (use false) fun _ _ _ => seq (e'.use live) fun v' v e =>
        guardR (closeR live S k b v' v e) fun _ => done (x := tail v) v'.tail (by paid)) (by
        subst eq
        exact fun z => ⟨fun ⟨q,_,p,_,p',c,e⟩ => by unfold yields at e; subst e; exact .lam q p p' c,
         fun h => by cases h with | lam q p p' c => exact ⟨q,_,p,_,p',c,rfl⟩⟩)⟩

def redexW {k b a e x A X} (eq : A = S.at_ a) (eq' : X = S.at_ x) (ty : TypeOf D.sig S.ctx A) (j : Types D.sig S.ctx X A)
    (use : (live : Bool) → Paid (Admit D S live a)) (use' : (live : Bool) → Paid (Admit D S live x)) :
    Walk D (S.put b X) e → Walk D S (.app (.lam k b a e) x)
  | .no bad => .no fun h => bad (by subst eq'; exact (fineRedex h).2.2)
  | .yes e' => .yes ⟨e'.out,by subst eq'; rw [atRedex,e'.eq],e'.ty,e'.typed,e'.formed,fun live =>
      recast (guardR (asksR ok w ⟨b,A⟩ ty) fun _ => guardR (givesR ok w b (x := X) ⟨_,j⟩) fun _ => seq (use false) fun _ _ _ =>
        seq (use' (live && b.consumes)) fun v' v _ => seq (e'.use live) fun u' u _ =>
        guardR (c := live = true → Fits b (u 0)) (whenR fun _ => by subst_vars; infer_instance) fun _ => done (x := plus (times b.weight v) (tail u)) ((v'.times b.weight).add u'.tail) (by paid)) (by
        subst eq eq'
        exact fun z => ⟨fun ⟨q,g,_,p,_,p',_,r,c,e⟩ => by unfold yields at e; subst e; exact .redex q ty j g p p' r c,
         fun h => by
          cases h with
          | redex q _ _ g p p' r c => exact ⟨q,g,_,p,_,p',_,r,c,rfl⟩
          | app no => cases no⟩)⟩

def splitW {x m t b c A B} (x' : Good D S x) (j : Types D.sig S.ctx x'.out (.sigma b c A B)) (ty : TypeOf D.sig S.ctx (.sigma b c A B)) :
    Sorted D (S.bind (.index (.sigma b c A B))) m → Walk D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t → Walk D S (.split x m t)
  | .no bad,_ => .no fun h => bad ((fineSplit ok w h).2.2 (x'.eq ▸ j) ty).1
  | _,.no bad => .no fun h => bad ((fineSplit ok w h).2.2 (x'.eq ▸ j) ty).2
  | .yes m' _ l n,.yes t' => finish (out := .split x'.out m'.out t'.out)
      (by rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩,x'.eq,m'.eq,t'.eq])
      (splitAnswer ok w j ty (.yes l n) t'.ans) fun h live =>
      recast (seq (x'.use live) fun u' u _ => seq (m'.use false) fun _ _ _ => seq (t'.use live) fun v' v _ =>
        guardR (c := live = true → Fits b (v 1) ∧ Fits c (v 0)) (whenR fun _ => by subst_vars; infer_instance) fun _ => done (x := plus u (tail (tail v))) (u'.add v'.tail.tail) (by paid)) fun z =>
        ⟨fun ⟨_,p,_,q,_,r,c,e⟩ => by unfold yields at e; subst e; exact .split (x'.eq ▸ j) ty p q r c,
         fun a => by
          obtain ⟨_,_,_,p,q,r,c,e⟩ := splitAt ok w (x'.eq ▸ j) ty
            (by rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩,← x'.eq,← m'.eq,← t'.eq]; exact h) a
          exact ⟨_,p,_,q,_,r,c,e.symm⟩⟩
end

/-! ## Lists -/

inductive Goods (D : Fams) (S : Scope) (xs : List Expr) where
  | yes (g : Each (Good D S) xs)
  | no (bad : ¬ ∀ x ∈ xs, Fine D S x)

def gather : {xs : List Expr} → Each (Walk D S) xs → Goods D S xs
  | _,.nil => .yes .nil
  | _,.cons (.no bad) _ => .no fun h => bad (h _ (List.mem_cons_self ..))
  | _,.cons (.yes x) xs => match gather xs with
    | .yes xs => .yes (.cons x xs)
    | .no bad => .no fun h => bad fun y m => h y (List.mem_cons_of_mem _ m)

def outs : {xs : List Expr} → Each (Good D S) xs → List Expr
  | _,.nil => []
  | _,.cons x xs => x.out::outs xs
theorem outsEq : {xs : List Expr} → (ws : Each (Good D S) xs) → outs ws = xs.map S.at_
  | _,.nil => rfl
  | _,.cons x xs => by rw [outs,x.eq,outsEq xs,List.map_cons]
def answers : {xs : List Expr} → (ws : Each (Good D S) xs) → Each (Answer D.sig S.ctx) (outs ws)
  | _,.nil => .nil
  | _,.cons x xs => .cons x.ans (answers xs)
theorem allHas : {xs : List Expr} → (ws : Each (Good D S) xs) → ∀ x ∈ outs ws, Has D.sig S.ctx x
  | _,.nil => fun _ m => nomatch m
  | _,.cons x xs => List.forall_mem_cons.mpr ⟨⟨_,x.typed⟩,allHas xs⟩

def handsR (ok : Ready D.sig) (w : Formed D.sig S.ctx) (live : Bool) : (ms : List Mode) → {xs : List Expr} → Each (Good D S) xs → Paid (Hands D S live ms xs)
  | [],_,.nil => recast (done (x := zero) .none (by paid)) fun z => ⟨fun e => by unfold yields at e; subst e; exact .nil,fun h => by cases h; rfl⟩
  | [],_,.cons _ _ | _::_,_,.nil => impossible fun _ h => nomatch h
  | b::ms,_,.cons x xs => recast (seq (x.use (live && b.consumes)) fun u' u _ => guardR (givesAt ok w b x.eq ⟨_,x.typed⟩) fun _ =>
      seq (handsR ok w live ms xs) fun v' v _ => done (x := plus (times b.weight u) v) ((u'.times b.weight).add v') (by paid)) fun z =>
      ⟨fun ⟨_,p,g,_,r,e⟩ => by unfold yields at e; subst e; exact .cons p g r,fun h => by cases h with | cons p g r => exact ⟨_,p,g,_,r,rfl⟩⟩

theorem growAny {key : String} {m m' : Expr} {fs : List Field} {bits : List Bool} {s s' o : Branch} (r : s.recursive = s'.recursive)
    (h : UK2.grow key m s fs bits = .ok o) : ∃ o', UK2.grow key m' s' fs bits = .ok o' ∧ o'.recursive = o.recursive := by
  induction fs generalizing bits s s' with
  | nil => cases bits <;> simp [UK2.grow,throw] at h ⊢; subst h; exact r.symm
  | cons f fs ih =>
    cases bits with
    | nil => simp [UK2.grow,throw] at h
    | cons b bs =>
      cases b with
      | false => rw [UK2.grow] at h ⊢; exact ih (by simp [Branch.push,r]) h
      | true => cases f with
        | stored => rw [UK2.grow] at h; contradiction
        | child => rw [UK2.grow] at h ⊢; exact ih (by simp [Branch.push,r]) h

/-- Which fields recur does not depend on the parameters, nor on the motive. -/
theorem scopeAny {n k qs qs' r bits m m' b} (h : branchScope n k qs r bits m = .ok b) :
    ∃ b', branchScope n k qs' r bits m' = .ok b' ∧ b'.recursive = b.recursive := by
  obtain ⟨x,y,z⟩ := scopeOK h
  obtain ⟨o,p,q⟩ := growAny (m' := m') (s := {originals := qs.reverse}) (s' := {originals := qs'.reverse}) rfl z
  exact ⟨o,scopeOf x y p,q⟩

def branchesR (live : Bool) (n : Nat) (k : String) : (rs : List (Row × Nat)) → (p : Routes) → {xs : List Expr} → Each (Good D S) xs →
    Via denPlans (Branches D S live n k (rs.zip (p.zip xs)))
  | [],_,_,_ => none' (by simp)
  | _::_,[],_,_ => none' (by simp)
  | _::_,_::_,_,.nil => none' (by simp)
  | (r,j)::rs,bits::p,_,.cons x xs => recast (ask (M1.Total.Real.lookup (branchScope n k [] r bits (.univ 0)).toOption) fun s => seq (x.use live) fun u' u _ =>
      seq (branchesR live n k rs p xs) fun ps' ps _ => done (x := (s.recursive,u)::ps) ((s.recursive,u')::ps') (by paid)) fun z =>
      ⟨fun ⟨_,s,_,a,_,b,e⟩ => by unfold yields at e; subst e; exact .branch (M1.Total.fromSome s) a b,
       fun h => by
        cases h with
        | branch s a b =>
          obtain ⟨o,s',e⟩ := scopeAny (qs' := []) (m' := .univ 0) s
          exact ⟨o,by unfold found; rw [s']; rfl,_,a,_,b,by rw [e]; rfl⟩⟩
where none' {cs : Cases} (e : cs = []) : Via denPlans (Branches D S live n k cs) :=
  recast (done (x := []) [] (by paid)) fun z => by subst e; exact ⟨fun e => by unfold yields at e; subst e; exact .empty,fun h => by cases h; rfl⟩

section
variable (ok : Ready D.sig) (w : Formed D.sig S.ctx)
include ok w

def famW (k : String) {xs : List Expr} : Goods D S xs → Walk D S (.fam k xs)
  | .no bad => .no fun h => bad (fineFam h)
  | .yes ws => finish (out := .fam k (outs ws)) (by rw [atFam,outsEq]) (familyAnswer ok w k _ (answers ws)) fun _ live =>
      recast (ask (M1.Total.Real.lookup (D.sig.find k)) fun f => seq (handsR ok w false (f.shape.indices.map fun _ => .index) ws) fun _ _ _ =>
        guardR (filledAt ok w (outsEq ws) (allHas ws) (D.need k)) fun _ => done (x := zero) .none (by paid)) fun z =>
        ⟨fun ⟨_,f,_,h,q,e⟩ => by unfold yields at e; subst e; exact .fam f h q,fun h => by cases h with | fam f h q => exact ⟨_,f,_,h,q,rfl⟩⟩

def introW (k : String) (i : Nat) {xs : List Expr} : Goods D S xs → Walk D S (.intro k i xs)
  | .no bad => .no fun h => bad (fineIntro h)
  | .yes ws => finish (out := .intro k i (outs ws)) (by rw [atIntro,outsEq]) (constructorAnswer ok w k i _ (answers ws)) fun _ live =>
      recast (ask (M1.Total.Real.lookup (D.sig.find k)) fun f => ask (M1.Total.Real.lookup f.shape.rows[i]?) fun r =>
        seq (handsR ok w live ((r.fields.map (Field.binding k)).map Binder.mode) ws) fun u' u _ =>
        guardR (filledAt ok w (outsEq ws) (allHas ws) (D.need k)) fun _ => done (x := u) u' (by paid)) fun z =>
        ⟨fun ⟨_,f,_,r,_,h,q,e⟩ => by unfold yields at e; subst e; exact .intro f r h q,
         fun h => by cases h with | intro f r h q => exact ⟨_,f,_,r,_,h,q,rfl⟩⟩

def elimW (k : String) (p : Routes) {m x : Expr} {bs : List Expr} : Walk D S m → Goods D S bs → Walk D S x → Walk D S (.elim k p m bs x)
  | .no bad,_,_ => .no fun h => bad (fineElim h).1
  | _,.no bad,_ => .no fun h => bad (fineElim h).2.1
  | _,_,.no bad => .no fun h => bad (fineElim h).2.2
  | .yes m',.yes ws,.yes x' => finish (out := .elim k p m'.out (outs ws) x'.out) (by rw [atElim,outsEq,m'.eq,x'.eq])
      (settle ok w (elimAnswer ok w k p _ _ _ m'.ans (answers ws) x'.ans)) fun _ live =>
      recast (ask (M1.Total.Real.lookup (D.sig.find k)) fun f => guardR (c := p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length) inferInstance fun _ =>
        seq (m'.use false) fun _ _ _ => seq (x'.use live) fun u' u _ => seq (branchesR live f.params k f.shape.rows.zipIdx p ws) fun ps' ps _ =>
        done (x := plus u (spent ps)) (u'.add (spentOf ps')) (by paid)) fun z =>
        ⟨fun ⟨_,f,⟨l,l'⟩,_,a,_,b,_,c,e⟩ => by unfold yields at e; subst e; exact .elim f l l' a b c,
         fun h => by cases h with | elim f l l' a b c => exact ⟨_,f,⟨l,l'⟩,_,a,_,b,_,c,rfl⟩⟩
end

/-! ## The walk -/

def walk (ok : Ready D.sig) : {S : Scope} → Known D S → (t : Expr) → Walk D S t
  | _,_,.univ l => univW l
  | _,n,.var i => varW n i
  | _,_,.global _ => .no fun ⟨_,_,_,h⟩ => nomatch h
  | _,n,.pi _ b a e => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (finePi h).1
    | .yes a' _ l j => piW ok n.formed a'.eq ⟨l,j⟩ l j a'.use ((walk ok (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e).sorted ok (formedOn n.formed (b := ⟨b,_⟩) ⟨l,j⟩))
  | S,n,.sigma b _ a e => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (fineSigma h).1
    | .yes a' _ l j => sigmaW ok n.formed a'.eq ⟨l,j⟩ l j a'.use ((walk ok (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e).sorted ok (formedOn n.formed (b := ⟨b,_⟩) ⟨l,j⟩))
  | _,n,.lam _ b a e => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (fineLam h).1
    | .yes a' _ l j => lamW ok n.formed a'.eq ⟨l,j⟩ l j a'.use (walk ok (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e)
  | S,n,.app (.lam _ b a e) x => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (fineRedex h).1
    | .yes a' _ l j => match walk ok n x with
      | .no bad => .no fun h => bad (fineRedex h).2.1.2
      | .yes x' => match against ok n.formed (a := a'.out) ⟨l,j⟩ x'.ans with
        | .isFalse bad => .no fun h => bad (x'.eq ▸ a'.eq ▸ (fineRedex h).2.1.1)
        | .isTrue t => redexW ok n.formed a'.eq x'.eq ⟨l,j⟩ t a'.use x'.use (walk ok (n.put (m := b) t ⟨l,j⟩) e)
  | _,n,.app (.var i) x => appW ok n.formed rfl (walk ok n (.var i)) (walk ok n x)
  | _,n,.app (.global k) x => appW ok n.formed rfl (walk ok n (.global k)) (walk ok n x)
  | _,n,.app (.univ l) x => appW ok n.formed rfl (walk ok n (.univ l)) (walk ok n x)
  | _,n,.app (.pi k b a e) x => appW ok n.formed rfl (walk ok n (.pi k b a e)) (walk ok n x)
  | _,n,.app (.sigma b c a e) x => appW ok n.formed rfl (walk ok n (.sigma b c a e)) (walk ok n x)
  | _,n,.app (.app f y) x => appW ok n.formed rfl (walk ok n (.app f y)) (walk ok n x)
  | _,n,.app (.pack s y z) x => appW ok n.formed rfl (walk ok n (.pack s y z)) (walk ok n x)
  | _,n,.app (.split y m t) x => appW ok n.formed rfl (walk ok n (.split y m t)) (walk ok n x)
  | _,n,.app (.fam k ys) x => appW ok n.formed rfl (walk ok n (.fam k ys)) (walk ok n x)
  | _,n,.app (.intro k i ys) x => appW ok n.formed rfl (walk ok n (.intro k i ys)) (walk ok n x)
  | _,n,.app (.elim k p m bs y) x => appW ok n.formed rfl (walk ok n (.elim k p m bs y)) (walk ok n x)
  | _,n,.pack a x y => packW ok n.formed ((walk ok n a).sorted ok n.formed) (walk ok n x) (walk ok n y)
  | _,n,.split x m t => match walk ok n x with
    | .no bad => .no fun h => bad (fineSplit ok n.formed h).1
    | .yes x' => match opens ok n.formed x'.ans with
      | .no bad => .no fun h => bad (x'.eq ▸ (fineSplit ok n.formed h).2.1)
      | .yes b c A B j ty _ =>
        have l := (needs ty.choose_spec).1
        have r := (needs ty.choose_spec).2
        splitW ok n.formed x' j ty ((walk ok (n.bind ok (.index _) ty) m).sorted ok (formedOn n.formed ty))
          (walk ok ((n.bind ok ⟨b,A⟩ l).bind ok ⟨c,B⟩ r) t)
  | _,n,.fam k xs => famW ok n.formed k (gather (Each.build xs fun x _ => walk ok n x))
  | _,n,.intro k i xs => introW ok n.formed k i (gather (Each.build xs fun x _ => walk ok n x))
  | _,n,.elim k p m bs x => elimW ok n.formed k p (walk ok n m) (gather (Each.build bs fun b _ => walk ok n b)) (walk ok n x)
termination_by _ _ t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)


/-! ## Shared normal forms

Each scope has its own table. Only the computation of a child is shared:
`Each` still has a cons for *each* field, and `handsR` charges all of them. -/
namespace DAG
open UK2.Shared
variable (ok : Ready D.sig) (n : Known D S)
abbrev WalkStore := UK2.Shared.Table (β := Walk D S) (walk ok n)

def fields (go : ∀ t, StateM (WalkStore ok n) (Result (walk ok n t))) :
    (xs : List Expr) → StateM (WalkStore ok n) (Result (Each.build xs fun x _ => walk ok n x))
  | [] => pure ⟨.nil,rfl⟩
  | x::xs => do
    let a ← go x
    let b ← fields go xs
    return ⟨.cons a.val b.val,by rw [a.property,b.property]; rfl⟩

/-- A demand can be asked at either liveness. Forcing it twice still
supplies two inputs to the addition above. -/
def reuse {t : Expr} (w : Walk D S t) : Walk D S t :=
  match w with
  | .no h => .no h
  | .yes g =>
    let off := Thunk.mk fun _ => g.use false
    let on_ := Thunk.mk fun _ => g.use true
    .yes {g with use := fun
      | false => off.get
      | true => on_.get}

theorem reuse_eq {t : Expr} (w : Walk D S t) : reuse w = w := by
  cases w with
  | no => rfl
  | yes g =>
    have h : (fun | false => (Thunk.mk fun _ => g.use false).get
                  | true => (Thunk.mk fun _ => g.use true).get : (b : Bool) → Paid (Admit D S b t)) = g.use := by
      funext b; cases b <;> rfl
    unfold reuse
    simp only [h]

def visit : (fuel : Nat) → (t : Expr) → StateM (WalkStore ok n) (Result (walk ok n t))
  | 0,t => pure ⟨walk ok n t,rfl⟩
  | fuel+1,t => memo (f := walk ok n) t 0 t exprEq <|
    match t with
    | .intro k i xs => do
      let ws ← fields ok n (visit fuel) xs
      return ⟨reuse (introW ok n.formed k i (gather ws.val)),by rw [reuse_eq,ws.property,walk]⟩
    | .fam k xs => do
      let ws ← fields ok n (visit fuel) xs
      return ⟨reuse (famW ok n.formed k (gather ws.val)),by rw [reuse_eq,ws.property,walk]⟩
    | .elim k p m bs x => do
      let u ← visit fuel m
      let ws ← fields ok n (visit fuel) bs
      let v ← visit fuel x
      return ⟨reuse (elimW ok n.formed k p u.val (gather ws.val) v.val),by rw [reuse_eq,u.property,v.property,ws.property,walk]⟩
    | .pack a x y => do
      let u ← visit fuel a
      let v ← visit fuel x
      let w ← visit fuel y
      return ⟨reuse (packW ok n.formed (u.val.sorted ok n.formed) v.val w.val),by rw [reuse_eq,u.property,v.property,w.property,walk]⟩
    | t => pure ⟨reuse (walk ok n t),reuse_eq _⟩

/-- A projection checks its subject in the current scope. The motive and
the body have their own binders, so neither uses the subject's table. -/
def project {x m t} (v : Walk D S x) : Walk D S (.split x m t) :=
  match v with
    | .no bad => .no fun h => bad (fineSplit ok n.formed h).1
    | .yes x' => match opens ok n.formed x'.ans with
      | .no bad => .no fun h => bad (x'.eq ▸ (fineSplit ok n.formed h).2.1)
      | .yes b c A B j ty _ =>
        have l := (needs ty.choose_spec).1
        have r := (needs ty.choose_spec).2
        splitW ok n.formed x' j ty ((walk ok (n.bind ok (.index _) ty) m).sorted ok (formedOn n.formed ty))
          (walk ok ((n.bind ok ⟨b,A⟩ l).bind ok ⟨c,B⟩ r) t)

def under {k b a e} (go : {T : Scope} → (m : Known D T) → (t : Expr) → Result (walk ok m t)) :
    Walk D S (.lam k b a e) :=
  match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (fineLam h).1
    | .yes a' _ l j => lamW ok n.formed a'.eq ⟨l,j⟩ l j a'.use (go (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e).val

theorem plainApp {f x} (h : IsLambda f = false) :
    appW ok n.formed h (walk ok n f) (walk ok n x) = walk ok n (.app f x) := by
  cases f <;> first | contradiction | (conv => rhs; rw [walk])

@[inline] def keep (t : Expr) (miss : StateM (WalkStore ok n) (Result (walk ok n t))) :=
  if t matches .split .. then memo (f := walk ok n) t 0 t exprEq miss else miss

/-- Follow projections through applications, pairs and branches. A lambda
starts a fresh table. Other subterms use the original walk. -/
def scan : (fuel : Nat) → {S : Scope} → (n : Known D S) → (t : Expr) →
    StateM (WalkStore ok n) (Result (walk ok n t))
  | 0,_,n,t => pure ⟨walk ok n t,rfl⟩
  | fuel+1,_,n,t =>
    keep ok n t <| match t with
    | .lam k b a e =>
      pure ⟨under ok n (fun m t => value (scan fuel m t)),by
        rw [walk,under]
        split <;> simp only [resultEq]⟩
    | .split x m t => do
      let v ← scan fuel n x
      return ⟨reuse (project ok n v.val),by
        rw [reuse_eq,v.property]
        unfold project
        conv => rhs; rw [walk]⟩
    | .app f x => if h : IsLambda f = false then do
        let u ← scan fuel n f
        let v ← scan fuel n x
        return ⟨appW ok n.formed h u.val v.val, by rw [u.property,v.property,plainApp]⟩
      else pure ⟨walk ok n (.app f x),rfl⟩
    | .pack a x y => do
      let v ← scan fuel n x
      let w ← scan fuel n y
      return ⟨packW ok n.formed ((walk ok n a).sorted ok n.formed) v.val w.val,by
        rw [v.property,w.property,walk]⟩
    | .elim k p m bs x => do
      let ws ← fields ok n (scan fuel n) bs
      let v ← scan fuel n x
      return ⟨elimW ok n.formed k p (walk ok n m) (gather ws.val) v.val,by rw [v.property,ws.property,walk]⟩
    | t => pure ⟨walk ok n t,rfl⟩

/-- A projection can hide a large group from the branching test. Keep
common prefixes when writing names, with the depth as part of the key. -/
def writeGroup (a : UK2.Shared.Action) (f : Nat → Expr → Expr) (law : ∀ d t, a.step d t f = f d t)
    (d : Nat) (t : Expr) :=
  if longGroup t then (value (transform a f law limit d t)).val
  else UK2.Shared.run a f law d t

@[csimp] theorem writeGroup_eq : @UK2.Shared.run = @writeGroup := by
  funext a f law d t
  unfold writeGroup
  split
  · rw [run_eq, resultEq]
  · rfl

def cached (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :=
  if group t then (value (scan ok limit n t)).val else walk ok n t

@[csimp] theorem cached_eq : @walk = @cached := by
  funext D ok S n t
  unfold cached; split
  · exact (value (scan ok limit n t)).property.symm
  · rfl

end DAG

/-- Open the parameters with the usual rules. A new context starts a fresh
table. Descending into a field does not reset the table. -/
def sharedWalk (ok : Ready D.sig) : {S : Scope} → Known D S → (t : Expr) → Walk D S t
  | _,n,.pi _ b a e => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (finePi h).1
    | .yes a' _ l j => piW ok n.formed a'.eq ⟨l,j⟩ l j a'.use ((sharedWalk ok (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e).sorted ok (formedOn n.formed (b := ⟨b,_⟩) ⟨l,j⟩))
  | _,n,.lam _ b a e => match (walk ok n a).sorted ok n.formed with
    | .no bad => .no fun h => bad (fineLam h).1
    | .yes a' _ l j => lamW ok n.formed a'.eq ⟨l,j⟩ l j a'.use (sharedWalk ok (n.bind ok ⟨b,a'.out⟩ ⟨l,j⟩) e)
  | _,n,t => if UK2.Shared.large t then (UK2.Shared.value (DAG.visit ok n limit t)).val else walk ok n t

/-! ## Entries and terms -/

def typeR (ok : Ready D.sig) (n : Known D S) (a : Expr) : Decidable (TypeOf D.sig S.ctx (S.at_ a) ∧ ∃ u, Admit D S false a u) :=
  match (sharedWalk ok n a).sorted ok n.formed with
  | .no bad => .isFalse fun ⟨⟨l,j⟩,u,h⟩ => bad ⟨⟨l,j⟩,⟨_,j⟩,_,u,h⟩
  | .yes g ty _ _ => both (.isTrue ty) fun _ => existsR (g.use false)

def reusableR (r : Ctx) (s : Sparse) : Decidable (Reusable r s.den) := eachR r s (P := fun m d => m.weight.get 0 = .many ∧ Fits m d) fun _ _ => inferInstance

private def sparseReuse (S : Scope) (s : Sparse) : Decidable (Reusable S.frame s.den) :=
  frameEach S s (P := fun m d => m.weight.get 0 = .many ∧ Fits m d) fun _ _ => inferInstance

theorem frameReuse_eq (S s) : reusableR S.frame s = sparseReuse S s := Subsingleton.elim ..

def budgetR (r : Ctx) (u : Uses) : Decidable (Budget r u) :=
  @decidable_of_iff _ (∀ i : Fin r.length, Fits r[i.val].mode (u i.val))
    ⟨fun h i b e => by obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e; exact h ⟨i,l⟩,
     fun h i => h i.val _ (List.getElem?_eq_getElem i.isLt)⟩ inferInstance

/-- A term against a type that is known to be one. -/
def bodyR (ok : Ready D.sig) (n : Known D S) {a : Expr} (ty : TypeOf D.sig S.ctx a) (live : Bool) (t : Expr) {P : Uses → Prop}
    (p : (s : Sparse) → Decidable (P s.den)) : Decidable (Types D.sig S.ctx (S.at_ t) a ∧ ∃ u, Admit D S live t u ∧ P u) :=
  match sharedWalk ok n t with
  | .no bad => .isFalse fun ⟨j,u,h,_⟩ => bad ⟨⟨_,j⟩,_,u,h⟩
  | .yes g => both (match against ok n.formed ty g.ans with
      | .isTrue j => .isTrue (g.eq ▸ j)
      | .isFalse bad => .isFalse fun j => bad (g.eq ▸ j)) fun _ => satisfies (g.use live) fun s _ e => by subst e; exact p s

/-- What a check of an entry leaves: the scope with the entry, computed once. -/
inductive Step (D : Fams) (S : Scope) (i : Item) where
  | yes (ok : ItemOK D S i) (T : Scope) (eq : T = S.add i) (known : Known D T)
  | no (bad : ¬ ItemOK D S i)

/-- An open substitution under binders can copy large arguments into both
the body and its annotations. Keep the redex until the entry is used. -/
private def nestedRedex : Expr → Bool
  | .lam _ _ _ t => nestedRedex t
  | .app (.app (.lam ..) _) _ => true
  | _ => false

private def saveBody (n : Known D S) (i : Item) (h : ItemOK D S i)
    (t x a : Expr) (e : i.body = some t) (p : x = S.at_ t)
    (r : Types D.sig S.ctx x a) (j : TypeOf D.sig S.ctx a) : Step D S i :=
  .yes h (S.put i.mode x) (by simp only [Scope.add,e,p]) (n.put r j)

/-- Lifting the ambient context preserves the closedness test under binders. -/
private theorem withinLift (n k : Nat) (t : Expr) :
    within (k+n) (lift n t) = within k t := by
  let f := fun (d i : Nat) => Expr.var (i+n+d)
  suffices ∀ d, d ≤ k → within (k+n) (mapVars f d t) = within k t from this 0 (Nat.zero_le _)
  induction t using Expr.rec (motive_2 := fun xs => ∀ k d, d ≤ k →
      withinAll (k+n) (xs.map (mapVars f d)) = withinAll k xs) generalizing k with
  | var i =>
    try intro d h
    rw [mapVars]
    split <;> simp [f,within] <;> omega
  | _ =>
    try intro d h
    simp only [mapVars,within,withinAll,List.map_nil,List.map_cons,
      Nat.add_right_comm _ n 1,Nat.add_right_comm _ n 2]
    <;> simp_all

private def underBinder (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i

private def assign (p : Nat → Bool) (v : Bool) : Nat → Bool
  | 0 => v
  | i+1 => p i

mutual
/-- Follow place on the written term, substituting closedness bits for bodies. -/
private def closedPlace (p : Nat → Bool) : Expr → Bool
  | .var i => p i
  | .global _ | .univ _ => true
  | .lam _ _ a e | .pi _ _ a e | .sigma _ _ a e =>
    closedPlace p a && closedPlace (underBinder p) e
  | .app (.lam _ _ _ e) x => closedPlace (assign p (closedPlace p x)) e
  | .app f x => closedPlace p f && closedPlace p x
  | .pack a x y => closedPlace p a && closedPlace p x && closedPlace p y
  | .split x m t =>
    closedPlace p x && closedPlace (underBinder p) m && closedPlace (underBinder (underBinder p)) t
  | .fam _ xs | .intro _ _ xs => closedEach p xs
  | .elim _ _ m bs x => closedPlace p m && closedEach p bs && closedPlace p x
private def closedEach (p : Nat → Bool) : List Expr → Bool
  | [] => true
  | x::xs => closedPlace p x && closedEach p xs
end

private theorem closedPlace_eq (s : Sub) (t : Expr) : ∀ k p, (∀ i, p i = within k (s i)) →
    closedPlace p t = within k (place s t) := by
  have bind {s : Sub} {k p} (h : ∀ i, p i = within k (s i)) :
      ∀ i, underBinder p i = within (k+1) (up s i) := by
    intro i
    cases i <;> simp [underBinder,up,within,withinLift,h]
  induction s,t using place.induct (motive_2 := fun s xs => ∀ k p, (∀ i, p i = within k (s i)) →
    closedEach p xs = withinAll k (placeAll s xs)) with
  | case1 => intro k p h; rw [place,closedPlace,h]
  | case2 | case3 | case14 => intros; rfl
  | case4 _ _ _ _ _ a b | case5 _ _ _ _ _ a b | case6 _ _ _ _ _ a b =>
    intro k p h; rw [place,closedPlace,within,a _ _ h,b _ _ (bind h)]
  | case7 _ _ _ _ _ _ a b =>
    intro k p h; rw [place,closedPlace,a _ _ h]
    apply b
    intro i; cases i <;> simp [assign,put,h]
  | case8 _ _ _ no a b =>
    intro k p h; rw [place,closedPlace,within,a _ _ h,b _ _ h] <;> exact no
  | case9 _ _ _ _ a b c =>
    intro k p h; rw [place,closedPlace,within,a _ _ h,b _ _ h,c _ _ h]
  | case10 _ _ _ _ a b c =>
    intro k p h; rw [place,closedPlace,within,a _ _ h,b _ _ (bind h),c _ _ (bind (bind h))]
  | case11 _ _ _ a | case12 _ _ _ _ a =>
    intro k p h; rw [place,closedPlace,within,a _ _ h]
  | case13 _ _ _ _ _ _ a b c =>
    intro k p h; rw [place,closedPlace,within,a _ _ h,b _ _ h,c _ _ h]
  | case15 _ _ _ a b =>
    rename_i h; rw [placeAll,closedEach,withinAll,a _ _ h,b _ _ h]

private def Known.closedAt (n : Known D S) (i : Nat) : Bool :=
  match n.cells[i]? with
  | some c => c.value.get.closed
  | none => closedBody (S.sub i)

private theorem Known.closedAt_eq (n : Known D S) (i : Nat) :
    n.closedAt i = within 0 (S.sub i) := by
  unfold closedAt
  split
  · rename_i c h
    rw [(n.typed i c h).2.1, Cell.atIs, c.exactValue]
    change within 0 c.val = within 0 (lift (n.depth-c.depth) c.val)
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; rwa [closedLift h]
    · intro h
      rw [← withinLift (n.depth-c.depth) 0 c.val, ← required_le]
      exact Nat.le_trans ((required_le _ _).mpr h) (Nat.zero_le _)
  · exact closedBody_eq _

open IdleTest in
/-- A shared source may itself be a large DAG. Keep the original table path for it. -/
private def Known.closedSource (n : Known D S) (t x : Expr) : Bool :=
  if fastVisit 0 0 (budget+2) t == 1 then closedBody x else closedPlace n.closedAt t

private theorem Known.closedSource_eq (n : Known D S) (t x : Expr) (p : x = S.at_ t) :
    n.closedSource t x = within 0 x := by
  unfold closedSource
  split
  · exact closedBody_eq x
  · rw [p]; exact closedPlace_eq S.sub t 0 n.closedAt n.closedAt_eq

private def Known.sourceCell (n : Known D S) (t : Expr) (x a : Thunk Expr)
    (p : x.get = S.at_ t) : Cell :=
  have h : n.closedSource t x.get = within 0 x.get :=
    n.closedSource_eq t x.get p
  ⟨n.depth,.mk fun _ => ⟨x.get,n.closedSource t x.get,fun u => h.symm.trans u⟩,
    .mk fun _ => .make a.get,h⟩

private theorem Known.sourceCell_eq (n : Known D S) (t : Expr) (x a : Thunk Expr)
    (p : x.get = S.at_ t) : n.sourceCell t x a p = Cell.make n.depth x a := by
  simp only [sourceCell, Cell.make]
  congr 1
  apply Thunk.ext
  have h : n.closedSource t x.get = within 0 x.get := n.closedSource_eq t x.get p
  by_cases z : within 0 x.get = true <;> simp [Thunk.get] at h z <;> simp [Thunk.get,Body.make,z,h]

private def Known.putSource (n : Known D S) {m : Mode} (t : Expr) {x a : Thunk Expr}
    (p : x.get = S.at_ t) (j : Types D.sig S.ctx x.get a.get) (u : TypeOf D.sig S.ctx a.get) :
    Known D ⟨m::S.names,S.ctx,OneContext.putLazy S.sub x⟩ where
  cells := n.sourceCell t x a p :: n.cells
  depth := n.depth
  length := by simp [n.length]
  formed := n.formed
  typed := by
    rw [sourceCell_eq]
    exact (n.putLazy (m := m) (x := x) (a := a) j u).typed

private theorem Known.putSource_eq (n : Known D S) {m : Mode} (t : Expr) {x a : Thunk Expr}
    (p : x.get = S.at_ t) (j : Types D.sig S.ctx x.get a.get) (u : TypeOf D.sig S.ctx a.get) :
    n.putSource (m := m) t (x := x) (a := a) p j u = n.putLazy (x := x) (a := a) j u := by
  simp [putSource,sourceCell_eq,putLazy,Cell.checked]

private def delayBody (n : Known D S) (i : Item) (h : ItemOK D S i)
    (t x a : Expr) (e : i.body = some t) (p : x = S.at_ t)
    (r : Types D.sig S.ctx x a) (j : TypeOf D.sig S.ctx a) : Step D S i :=
  if n.depth != 0 then
    let v := if nestedRedex t then Thunk.mk fun _ => n.place t else Thunk.pure x
    have q : v.get = S.at_ t := by unfold v; split; exact n.placeIs t; exact p
    .yes h ⟨i.mode::S.names,S.ctx,putLazy S.sub v⟩
      (by simp only [Scope.add,e,putLazyIs,q]; rfl)
      (n.putSource t (x := v) (a := .pure a) q ((p.trans q.symm) ▸ r) j)
  else saveBody n i h t x a e p r j

@[csimp] theorem saveBody_eq : @saveBody = @delayBody := by
  funext D S n i h t x a e p r j
  unfold delayBody
  split
  · have same {T R : Scope} (q : T = S.add i) (u : R = S.add i) (k : Known D T) (l : Known D R)
        (c : k.cells = l.cells) (d : k.depth = l.depth) : Step.yes h T q k = Step.yes h R u l := by
      cases q; cases u; cases k; cases l; simp_all
    dsimp only
    erw [Known.putSource_eq]
    unfold saveBody
    apply same
    · have eq : (if nestedRedex t then Thunk.mk fun _ => n.place t else Thunk.pure x) = Thunk.pure x := by
        split; exact Thunk.ext ((n.placeIs t).trans p.symm); rfl
      simp [Known.put, Known.putLazy, Cell.checked, eq]
    · simp [Known.put, Known.putLazy]
  · rfl

def step (ok : Ready D.sig) (n : Known D S) (i : Item) : Step D S i :=
  match (sharedWalk ok n i.ty).sorted ok n.formed with
  | .no bad => .no fun h => bad ⟨h.type,⟨_,h.type.choose_spec⟩,false,h.shown⟩
  | .yes a _ l j => match existsR (a.use false) with
    | .isFalse bad => .no fun h => bad h.shown
    | .isTrue sh =>
      have T : TypeOf D.sig S.ctx (S.at_ i.ty) := ⟨l,a.eq ▸ j⟩
      match e : i.body with
      | none => .yes ⟨T,sh,fun t h => by rw [e] at h; cases h⟩ (S.bind ⟨i.mode,a.out⟩) (by simp only [Scope.add,e,a.eq]) (n.bind ok _ ⟨l,j⟩)
      | some t => match sharedWalk ok n t with
        | .no bad => .no fun h => by obtain ⟨j,_,u,a,_⟩ := h.body t e; exact bad ⟨⟨_,j⟩,_,u,a⟩
        | .yes x => match against ok n.formed (a := a.out) ⟨l,j⟩ x.ans with
          | .isFalse bad => .no fun h => bad (x.eq ▸ a.eq ▸ (h.body t e).1)
          | .isTrue r => match givesAt ok n.formed i.mode x.eq ⟨_,x.typed⟩ with
            | .isFalse bad => .no fun h => bad (h.body t e).2.1
            | .isTrue g => match satisfies (x.use i.mode.consumes) (test := fun u => i.mode.consumes = true → Reusable S.frame u)
                (fun s _ e => whenR fun _ => by subst e; exact sparseReuse S s) with
              | .isFalse bad => .no fun h => bad (h.body t e).2.2
              | .isTrue u => saveBody n i ⟨T,sh,fun t' h => by rw [e] at h; cases h; exact ⟨x.eq ▸ a.eq ▸ r,g,u⟩⟩
                  t x.out a.out e x.eq r ⟨l,j⟩

def itemR (ok : Ready D.sig) (n : Known D S) (i : Item) : Decidable (ItemOK D S i) := match step ok n i with
  | .yes h _ _ _ => .isTrue h
  | .no bad => .isFalse bad

/-- A module that was checked. -/
structure Module (D : Fams) where
  items : List Item
  scope : Scope
  eq : scope = OneContext.scope items
  built : Built D items
  known : Known D scope

def Module.empty : Module D := ⟨[],{},rfl,.nil,.empty⟩

def Module.push (ok : Ready D.sig) (m : Module D) (i : Item) : Option (Module D) := match step ok m.known i with
  | .yes h T e k => some ⟨i::m.items,T,by rw [e,m.eq]; rfl,.cons m.built (m.eq ▸ h),k⟩
  | .no _ => none

/-- Merge equal subterms before checking and retaining the entry. -/
def Module.insertShared (ok : Ready D.sig) (m : Module D) (i : Item) :=
  m.push ok (if i.body.any DAG.group then ShareCommon.shareCommon' i else i)

@[csimp] theorem Module.insertShared_eq : @Module.push = @Module.insertShared := by
  funext D ok m i
  unfold Module.insertShared
  split <;> rfl

/-- The checker accepts an entry exactly when the rules do. -/
theorem push_iff (ok : Ready D.sig) (m : Module D) (i : Item) : (m.push ok i).isSome = true ↔ ItemOK D (OneContext.scope m.items) i := by
  rw [← m.eq]
  unfold Module.push; split <;> simp_all

/-- The checker accepts a term exactly when the rules do. -/
def termR (ok : Ready D.sig) (n : Known D S) (t a : Expr) : Decidable (TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Admit D S false a u) ∧ ∃ u, TermOK D S t a u) :=
  match (sharedWalk ok n a).sorted ok n.formed with
  | .no bad => .isFalse fun h => bad ⟨h.1,⟨_,h.1.choose_spec⟩,_,h.2.1⟩
  | .yes A _ l j => match existsR (A.use false) with
    | .isFalse bad => .isFalse fun h => bad h.2.1
    | .isTrue sh => match bodyR ok n (a := A.out) ⟨l,j⟩ true t (fun s => budgetR S.frame s.den) with
      | .isTrue good => .isTrue ⟨⟨l,A.eq ▸ j⟩,sh,good.2.elim fun u h => ⟨u,A.eq ▸ good.1,h.1,h.2⟩⟩
      | .isFalse bad => .isFalse fun h => by obtain ⟨u,j,k,b⟩ := h.2.2; exact bad ⟨A.eq ▸ j,u,k,b⟩

#print axioms walk
#print axioms push_iff
#print axioms termR
end OneContext
