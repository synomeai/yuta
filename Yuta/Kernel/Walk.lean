import Yuta.Kernel.SlotCode
import Yuta.Kernel.Sharing
import Yuta.Kernel.Module
import Yuta.Kernel.Sparse
import Yuta.Kernel.Renaming

/-! The checker. One walk over a written term finds its type with the bodies in
their places, and what it pays for the names. It accepts exactly what the rules
accept. -/
open Yuta.Decision.Total (Via)
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Mode Fits Calls)
open Yuta.Decision.Total (reaches nf same StableForm stableOfSettled stableUnique Rule found require thenR yields both)
open Yuta.Decision.Total.Via

variable {D : Fams} {S : Scope} {g : Ctx}

/-! ## Evidence -/

theorem copiesNF {d free a} (sn : SN a) : copies d free (nf a sn) = true ↔ Copyable d free a := by
  obtain ⟨q,s⟩ := reaches sn
  exact ⟨fun c => ⟨_,q,c⟩,fun ⟨_,p,c⟩ => copiesStar c (Yuta.Typing.starOf (p.join.symm.trans q.join) s)⟩

def copyR {d : Sig} {free : Nat → Bool} {a : Expr} (sn : SN a) : Decidable (Copyable d free a) :=
  decidable_of_iff (copies d free (nf a sn) = true) (copiesNF sn)

@[inline] def whenR {p q : Prop} [Decidable p] (d : p → Decidable q) : Decidable (p → q) :=
  if h : p then match d h with
    | .isTrue y => .isTrue fun _ => y
    | .isFalse n => .isFalse fun f => n (f h)
  else .isTrue fun x => absurd x h

def asksR (ok : Ready D.sig) (w : Formed D.sig g) (b : Binder) (u : TypeOf D.sig g b.ty) : Decidable (Asks D.sig g b) :=
  whenR fun _ =>
    copyR (d := D.sig) (free := marks g) (typeSN ok w u)

def givesR (ok : Ready D.sig) (w : Formed D.sig g) (m : Mode) {x : Expr} (j : Has D.sig g x) : Decidable (Gives D.sig g m x) :=
  whenR fun _ =>
    copyR (d := D.sig) (free := marks g) (j.elim fun _ j => rawSN ok w j)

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
  if Yuta.Term.Shared.large t then Yuta.Term.Shared.equal (Yuta.Term.Shared.vars (fun _ _ => .univ 0) n t) t else within n t

@[csimp] theorem within_eq : @within = @sharedWithin := by
  funext n t; unfold sharedWithin; split
  · rw [Yuta.Term.Shared.equal_eq,← Yuta.Term.Shared.vars_eq,withinTest]
  · rfl

/-- What a name stands for, or its type. -/
structure Body where
  term : Expr
  /-- Cache the scope check only if we need to cross a binder. -/
  closed : Thunk Bool
  closed_eq : closed.get = within 0 term

/-- The body as it was when it was declared, computed when it is first used. The
type alone is asked for when an entry fills a hole: a proof can be far larger. -/
structure Cell where
  /-- How many entries without a body there were. -/
  depth : Nat
  value : Thunk Body
  type : Thunk Body

def Cell.val (c : Cell) := c.value.get.term
def Cell.ty (c : Cell) := c.type.get.term

theorem closedLift {n t} (h : within 0 t = true) : lift n t = t := withinSame _ t 0 h

def raise (n : Nat) (t : Expr) : Expr := if within 0 t then t else lift n t
theorem raiseIs (n t) : raise n t = lift n t := by
  unfold raise; split
  · rename_i h; exact (closedLift h).symm
  · rfl

def Body.make (x : Expr) : Body := ⟨x,.mk fun _ => within 0 x,rfl⟩
def Cell.make (d : Nat) (x a : Thunk Expr) : Cell := ⟨d,.mk fun _ => .make x.get,.mk fun _ => .make a.get⟩
theorem Cell.makeIs (d x a) : (make d x a).depth = d ∧ (make d x a).val = x.get ∧ (make d x a).ty = a.get :=
  ⟨rfl,rfl,rfl⟩

/-- A body as this one, where a thunk stands for `x`. -/
def putLazy (s : Sub) (x : Thunk Expr) : Sub
  | 0 => x.get
  | i+1 => s i
theorem putLazyIs (s x) : putLazy s x = Yuta.Metatheory.Sub.put s x.get := by funext i; cases i <;> rfl

def Body.at_ (b : Body) (n : Nat) : Expr :=
  if n = 0 then b.term else if b.closed.get then b.term else lift n b.term
theorem Body.atIs (b : Body) (n) : b.at_ n = lift n b.term := by
  unfold at_; split
  · subst n; rw [lift_zero]
  · rw [b.closed_eq]; exact raiseIs ..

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
  cells := ⟨k.depth+1,.pure (.make (.var 0)),.pure (.make (raise 1 b.ty))⟩::k.cells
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
      have t := Yuta.Typing.weaken ok.tidy t b
      rw [show ∀ l, lift 1 (.univ l) = .univ l from fun l => by simp [lift,mapVars]] at t
      have j := weaken ok.tidy j b
      simp only [Cell.atIs,up1] at e j t ⊢
      exact ⟨by omega,by rw [← e]; rfl,j,⟨_,t⟩⟩

/-- As `Scope.put`, for a body that nobody may ever look at. -/
def Known.putLazy (k : Known D S) {m : Mode} {x a : Thunk Expr} (j : Types D.sig S.ctx x.get a.get) (u : TypeOf D.sig S.ctx a.get) :
    Known D ⟨m::S.names,S.ctx,Yuta.Admission.putLazy S.sub x⟩ where
  cells := .make k.depth x a::k.cells
  depth := k.depth
  length := by simp [k.length]
  formed := k.formed
  typed := by
    intro i c h
    cases i with
    | zero =>
      cases h
      obtain ⟨p,q,r⟩ := Cell.makeIs k.depth x a
      simp only [Cell.atIs,p,q,r,Nat.sub_self,lift_zero]
      exact ⟨Nat.le_refl _,rfl,j,u⟩
    | succ i => exact k.typed i c h

def Known.put (k : Known D S) {m : Mode} {x a : Expr} (j : Types D.sig S.ctx x a) (u : TypeOf D.sig S.ctx a) : Known D (S.put m x) :=
  have e : (⟨m::S.names,S.ctx,Yuta.Admission.putLazy S.sub (.pure x)⟩ : Scope) = S.put m x := by rw [putLazyIs]; rfl
  e ▸ k.putLazy (x := .pure x) (a := .pure a) j u

/-! ## Bodies in their places, with every body renumbered at most once -/

/-- The cells say what `s` says, among `n` entries without a body. -/
def Reads (s : Sub) (cells : List Cell) (n : Nat) : Prop := ∀ i c, cells[i]? = some c → c.depth ≤ n ∧ s i = lift (n-c.depth) c.val

def Cell.fresh (n : Nat) : Cell := ⟨n+1,.pure (.make (.var 0)),.pure (.make (.univ 0))⟩

theorem Reads.bind {s cells n} (h : Reads s cells n) : Reads (up s) (.fresh n::cells) (n+1) := by
  intro i c e
  cases i with
  | zero => cases e; simp only [Cell.fresh,Nat.sub_self,lift_zero]; exact ⟨Nat.le_refl _,rfl⟩
  | succ i =>
    obtain ⟨l,e⟩ := h i c e
    exact ⟨by omega,by simp only [up]; rw [e,lift_add]; congr 1; omega⟩
theorem Reads.put {s cells n x a} (h : Reads s cells n) : Reads (Yuta.Metatheory.Sub.put s x.get) (.make n x a::cells) n := by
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
  | .app (.lam _ _ _ e) x => let x := placeFrom s cells n x; placeFrom (Sub.put s x) (.make n (.pure x) (.pure (.univ 0))::cells) n e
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


namespace Placing
open Yuta.Term.Shared
variable (s : Sub) (cs : List Cell) (n : Nat)

abbrev Store := Yuta.Term.Shared.Table (β := fun _ => Expr) (placeFrom s cs n)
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

def shared (t : Expr) := if large t then (run s cs n t).val else placeFrom s cs n t

@[csimp] theorem shared_eq : @placeFrom = @shared := by
  funext s cs n t
  unfold shared
  split
  · exact (run s cs n t).property.symm
  · rfl
end Placing

def Known.place (k : Known D S) (t : Expr) : Expr := placeFrom S.sub k.cells k.depth t
theorem Known.placeIs (k : Known D S) (t : Expr) : k.place t = S.at_ t :=
  placeFromIs _ _ _ _ fun i c e => by
    obtain ⟨l,h,_⟩ := k.typed i c e
    exact ⟨l,by rw [h,Cell.atIs]⟩

/-- The body of a split needs the two declarations in telescope order. -/
@[inline] def Known.bindPair (ok : Ready D.sig) (n : Known D S) {b c A B}
    (ty : TypeOf D.sig S.ctx (.sigma b c A B)) : Known D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) :=
  have parts := Has.sigma ⟨_,ty.choose_spec⟩
  (n.bind ok ⟨b,A⟩ parts.1).bind ok ⟨c,B⟩ parts.2

/-! ## What a term needs of its parts -/

def Fine (D : Fams) (S : Scope) (t : Expr) := Has D.sig S.ctx (S.at_ t) ∧ ∃ live u, Admit D S live t u

theorem finePi {k b a e} (h : Fine D S (.pi k b a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    TypeOf D.sig (S.bind ⟨b,S.at_ a⟩).ctx ((S.bind ⟨b,S.at_ a⟩).at_ e) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atPi] at j
  obtain ⟨⟨l,u⟩,⟨r,v⟩⟩ := Has.pi ⟨_,j⟩
  cases h with
  | usePi _ x y => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,⟨r,v⟩,⟨_,v⟩,_,_,y⟩

theorem fineSigma {b c a e} (h : Fine D S (.sigma b c a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    TypeOf D.sig (S.bind ⟨b,S.at_ a⟩).ctx ((S.bind ⟨b,S.at_ a⟩).at_ e) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atSigma] at j
  obtain ⟨⟨l,u⟩,⟨r,v⟩⟩ := Has.sigma ⟨_,j⟩
  cases h with
  | useSigma _ _ x y => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,⟨r,v⟩,⟨_,v⟩,_,_,y⟩

theorem fineLam {k b a e} (h : Fine D S (.lam k b a e)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atLam] at j
  obtain ⟨⟨l,u⟩,v⟩ := Has.lam ⟨_,j⟩
  cases h with
  | useLam _ x y _ => exact ⟨⟨⟨l,u⟩,⟨_,u⟩,_,_,x⟩,v,_,_,y⟩

theorem fineRedex {k b a e x} (h : Fine D S (.app (.lam k b a e) x)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
    (Types D.sig S.ctx (S.at_ x) (S.at_ a) ∧ Fine D S x) ∧ Fine D (S.put b (S.at_ x)) e := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atRedex] at j
  cases h with
  | useRedex _ u v _ p q r _ => exact ⟨⟨⟨_,u⟩,⟨_,u⟩,_,_,p⟩,⟨v,⟨_,v⟩,_,_,q⟩,j,_,_,r⟩
  | useApp no => cases no

theorem fineApp {f x} (no : IsLambda f = false) (h : Fine D S (.app f x)) : Fine D S f ∧ Fine D S x := by
  obtain ⟨⟨_,j⟩,_,_,h⟩ := h
  rw [atApp no] at j
  obtain ⟨_,_,_,_,p,q⟩ := Has.app ⟨_,j⟩
  cases h with
  | useRedex => cases no
  | useApp _ _ x y _ => exact ⟨⟨⟨_,p⟩,_,_,x⟩,⟨_,q⟩,_,_,y⟩

theorem finePack {a x y} (h : Fine D S (.pack a x y)) : (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧ Fine D S x ∧ Fine D S y := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atPack] at j
  obtain ⟨⟨l,i⟩,_,_,_,_,_,p,q⟩ := j.pack
  cases h with
  | usePack _ a x y _ _ => exact ⟨⟨⟨l,i⟩,⟨_,i⟩,_,_,a⟩,⟨⟨_,p⟩,_,_,x⟩,⟨_,q⟩,_,_,y⟩

/-- The rule for `split`, at the one pair type that the checker computes. -/
theorem splitAt (ok : Ready D.sig) (w : Formed D.sig S.ctx) {x m t b c A B live u} (j : Types D.sig S.ctx (S.at_ x) (.sigma b c A B))
    (ty : TypeOf D.sig S.ctx (.sigma b c A B)) (h : Has D.sig S.ctx (S.at_ (.split x m t))) (a : Admit D S live (.split x m t) u) :
    ∃ v p q, Admit D S live x v ∧ Admit D (S.bind (.index (.sigma b c A B))) false m p ∧ Admit D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) live t q ∧
      (live = true → Fits b (q 1) ∧ Fits c (q 0)) ∧ u = plus v (tail (tail q)) := by
  cases a with
  | @useSplit b' c' a e _ _ _ _ _ _ _ _ _ _ f ty' x y z close =>
    have e' := Yuta.Typing.typeUnique f j
    obtain ⟨rfl,rfl,l,r⟩ := e'.sigma
    rw [atSplit (.index (.sigma b' c' a e)) ⟨b',a⟩ ⟨c',e⟩] at h
    obtain ⟨⟨_,n⟩,z'⟩ := Has.split ok.tidy f h
    exact ⟨_,_,_,x,Admit.retype ok y ⟨_,n⟩ (formedOn w (b := .index _) ty) (Retypes.refl.cons e'),Admit.retype ok z ⟨_,z'⟩ (pairScope w ty) ((Retypes.refl.cons l).cons r),close,rfl⟩

theorem fineSplit (ok : Ready D.sig) (w : Formed D.sig S.ctx) {x m t} (h : Fine D S (.split x m t)) :
    Fine D S x ∧ (∃ b c A B, Types D.sig S.ctx (S.at_ x) (.sigma b c A B)) ∧ ∀ {b c A B}, Types D.sig S.ctx (S.at_ x) (.sigma b c A B) →
      TypeOf D.sig S.ctx (.sigma b c A B) → (TypeOf D.sig (S.bind (.index (.sigma b c A B))).ctx ((S.bind (.index (.sigma b c A B))).at_ m) ∧
        Fine D (S.bind (.index (.sigma b c A B))) m) ∧ Fine D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t := by
  obtain ⟨j,_,_,a⟩ := h
  refine ⟨?_,?_,fun {b c A B} f ty => ?_⟩
  · cases a with | useSplit f _ x _ _ _ => exact ⟨⟨_,f⟩,_,_,x⟩
  · cases a with | useSplit f _ x _ _ _ => exact ⟨_,_,_,_,f⟩
  · obtain ⟨_,_,_,_,y,z,_⟩ := splitAt ok w f ty j a
    rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩] at j
    obtain ⟨⟨l,n⟩,z'⟩ := Has.split ok.tidy f j
    exact ⟨⟨⟨l,n⟩,⟨_,n⟩,_,_,y⟩,⟨_,z'⟩,_,_,z⟩

theorem handsEach {live ms xs u} (h : Hands D S live ms xs u) : ∀ x ∈ xs, ∃ live u, Admit D S live x u := by
  induction xs generalizing ms u with
  | nil => simp
  | cons x xs ih =>
    cases h with
    | useCons a _ r => exact List.forall_mem_cons.mpr ⟨⟨_,_,a⟩,ih r⟩

theorem branchesEach {live n k cs ps} (h : Branches D S live n k cs ps) : ∀ c ∈ cs, ∃ live u, Admit D S live c.2.2 u := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases h with
    | useBranch _ a r => exact List.forall_mem_cons.mpr ⟨⟨_,_,a⟩,ih r⟩

theorem fineFam {k xs} (h : Fine D S (.fam k xs)) : ∀ x ∈ xs, Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atFam] at j
  cases h with | useFam _ a _ => exact fun x m => ⟨allMap j.indices x m,handsEach a x m⟩

theorem fineIntro {k n xs} (h : Fine D S (.intro k n xs)) : ∀ x ∈ xs, Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atIntro] at j
  cases h with | useIntro _ _ a _ => exact fun x m => ⟨allMap j.fields x m,handsEach a x m⟩

theorem fineElim {k p m bs x} (h : Fine D S (.elim k p m bs x)) : Fine D S m ∧ (∀ b ∈ bs, Fine D S b) ∧ Fine D S x := by
  obtain ⟨j,_,_,h⟩ := h
  rw [atElim] at j
  obtain ⟨_,_,_,⟨_,lp,lb,_,_,⟨_,n⟩,i⟩,s,_⟩ := j.choose_spec.elimination
  cases h with
  | useElim f lp' lb' a c r =>
    refine ⟨⟨⟨_,n⟩,_,_,a⟩,fun b mem => ⟨allMap (armsAll lp lb i) b mem,?_⟩,⟨_,s⟩,_,_,c⟩
    obtain ⟨z,hz,rfl⟩ := caseOfArm lp' lb' mem
    exact branchesEach r z hz

/-! ## What a walk finds -/

-- Shared Good witness.
/-- `out` is the term with every body in its place. It is typed once. The demand
depends on `live`, which the type of an enclosing head may decide, so it waits
for that. -/
structure Good (D : Fams) (S : Scope) (t : Expr)
    (pay : Σ β : Type, β → Uses := ⟨Sparse,Sparse.den⟩) (A : Type := Unit) where
  out : Expr
  eq : out = S.at_ t
  ty : Expr
  typed : Types D.sig S.ctx out ty
  formed : TypeOf D.sig S.ctx ty
  payload : A
  use : (live : Bool) → Via pay.2 (Admit D S live t)

@[inline] def Good.ans {t pay A} (r : Good D S t pay A) : Answer D.sig S.ctx r.out := .yes r.ty r.typed r.formed
theorem Good.has {t pay A} (r : Good D S t pay A) : Has D.sig S.ctx (S.at_ t) := ⟨r.ty,r.eq ▸ r.typed⟩

-- A parent can request the delayed payload independently of live. Keeping
-- it outside Via lets even a failed usage check be projected unchanged.
@[inline] def Good.withPayload {t pay A B} (g : Good D S t pay A) (x : B) :
    Good D S t pay B := ⟨g.out,g.eq,g.ty,g.typed,g.formed,x,g.use⟩

-- Attach a result to the very same successful sparse bill. A consumer can
-- use a function as payload to defer expensive work past the budget gate.
@[inline] def Good.withResult {t} {A : Type} (g : Good D S t) (a : A) :
    Good D S t ⟨Sparse × A,fun z => z.1.den⟩ :=
  ⟨g.out,g.eq,g.ty,g.typed,g.formed,(),fun live =>
    ⟨(g.use live).run.map (·,a),fun u => by
      rw [Option.map_map]
      exact (g.use live).iff_run u⟩⟩

theorem Good.withResult_run {t} {A : Type} (g : Good D S t) (a : A) (live : Bool) :
    ((g.withResult a).use live).run = (g.use live).run.map (fun s => (s,a)) := rfl

theorem Good.withResult_fst {t} {A : Type} (g : Good D S t) (a : A) (live : Bool) :
    ((g.withResult a).use live).run.map Prod.fst = (g.use live).run := by
  rw [Good.withResult_run]
  cases (g.use live).run <;> rfl
-- End shared Good witness.

namespace WalkWith
open Surface.Machine.Direct
variable {t : Expr}

-- A parent may need a child's output before choosing its usage demand.
-- Visit is just the emitting instance of Good, with no nested record.
abbrev Visit (D : Fams) (S : Scope) (t : Expr) :=
  Good D S t (A := Thunk (Output D.sig S t))

@[inline] def Visit.good (v : Visit D S t) : Good D S t := v.withPayload ()

@[inline] def Visit.code (v : Visit D S t) : Thunk (Output D.sig S t) := v.payload

theorem Visit.reconstruct (v : Visit D S t) :
    (v.good.withPayload v.code : Visit D S t) = v := rfl

abbrev Payload (emit : Bool) (D : Fams) (S : Scope) (t : Expr) :=
  if emit then Thunk (Output D.sig S t) else Unit

abbrev View (emit : Bool) (D : Fams) (S : Scope) (t : Expr) :=
  Good D S t (A := Payload emit D S t)

variable {emit : Bool}

@[inline] def View.good : {e : Bool} → View e D S t → Good D S t
  | false, v => v
  | true, v => Visit.good v

@[inline] def View.full (v : View emit D S t) (h : emit = true) : Visit D S t :=
  by subst emit; exact v

inductive Checked (emit : Bool) (D : Fams) (S : Scope) (t : Expr) where
  | no (bad : ¬ Yuta.Admission.Fine D S t)
  | yes (v : View emit D S t)

end WalkWith

abbrev Walk (D : Fams) (S : Scope) (t : Expr) := WalkWith.Checked false D S t

/-- The answer determines both relations extensionally, even for queries
containing negation or quantification over modes. No extra walk is needed. -/
theorem Good.judgment_iff {t pay A} (g : Good D S t pay A)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) :
    ask (Join g.ty) (fun live u => (g.use live).run.map pay.2 = some u) ↔
      Judgment D S t ask := by
  have j : Types D.sig S.ctx (S.at_ t) g.ty := g.eq ▸ g.typed
  have types : Join g.ty = Types D.sig S.ctx (S.at_ t) :=
    funext fun _ => propext (exactTarget j)
  have uses : (fun live u => (g.use live).run.map pay.2 = some u) =
      (fun live => Admit D S live t) :=
    funext fun live => funext fun u => propext ((g.use live).iff_run u)
  rw [types,uses]

/-- Copyability of the result type is independent of the type chosen
by conversion. The exact linear demand is a separate premise. -/
theorem Good.copyable_iff {t pay A} (g : Good D S t pay A) (live : Bool) (u : Uses) :
    Copyable D.sig (marks S.ctx) g.ty ∧ (g.use live).run.map pay.2 = some u ↔
      Judgment D S t (fun ty use =>
        (∃ a, ty a ∧ Copyable D.sig (marks S.ctx) a) ∧ use live u) := by
  rw [← g.judgment_iff]
  exact and_congr_left fun _ => ⟨fun c => ⟨_,.refl _,c⟩,fun ⟨_,j,c⟩ => c.join j.symm⟩

def Walk.observes {t} (w : Walk D S t)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) : Prop :=
  match w with
  | .no _ => False
  | .yes g => ask (Join g.ty) (fun live u => (g.use live).run.map Sparse.den = some u)

/-- Exact boundary of the information retained by a refusal. This quantifies
over all answers satisfying the contract, including a possible refusal. -/
theorem Walk.exact_iff {t} (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) :
    (∀ w : Walk D S t, w.observes ask ↔ Judgment D S t ask) ↔
    (Judgment D S t ask → Fine D S t) := by
  constructor
  · intro h j
    exact Classical.byContradiction fun bad => (h (.no bad)).mpr j
  · intro required w
    cases w with
    | no bad => exact iff_of_false id (fun h => bad (required h))
    | yes g => exact g.judgment_iff ask

/-- The two directions of M1's Joint.project and fuse for the actual
checker result. The type may be convertible and the bill must be exact.
No second inductive tree or independent choice of split types is needed. -/
theorem Walk.joint_iff {t} (w : Walk D S t) (a : Expr) (live : Bool) (u : Uses) :
    w.observes (fun ty use => ty a ∧ use live u) ↔
      Types D.sig S.ctx (S.at_ t) a ∧ Admit D S live t u :=
  (Walk.exact_iff (D := D) (S := S) (t := t) (fun ty use => ty a ∧ use live u)).mpr
    (fun h => ⟨⟨a,h.1⟩,live,u,h.2⟩) w

/-- Test the expected type before forcing the requested usage channel.
The rule is a joint observation of this answer, even on refusal. -/
@[inline] def Walk.demand [Conversion] {t a} (w : Walk D S t) (ok : Ready D.sig)
    (n : Known D S) (ty : TypeOf D.sig S.ctx a) (live : Bool) :
    Paid (fun u => w.observes (fun typed use => typed a ∧ use live u)) :=
  match w with
  | .no _ => impossible fun _ => id
  | .yes g =>
    (g.ans.demand ok n.formed ty (fun _ => g.use live)).recast fun u =>
      and_congr (exactTarget g.typed).symm ((g.use live).iff_run u).symm

/-- Precisely when the graph of successful checks suffices as the only
judgment, for a fixed mode. Both projections may also be empty. -/
theorem Walk.projections_iff {t} (w : Walk D S t) (live : Bool) :
    let graph := fun a u => w.observes (fun ty use => ty a ∧ use live u)
    ((∀ a, Types D.sig S.ctx (S.at_ t) a ↔ ∃ u, graph a u) ∧
     (∀ u, Admit D S live t u ↔ ∃ a, graph a u)) ↔
    (Has D.sig S.ctx (S.at_ t) ↔ ∃ u, Admit D S live t u) := by
  simp only [Walk.joint_iff, Has]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun ⟨a,j⟩ => (h a).mp j |>.imp fun _ p => p.2,
           fun ⟨u,p⟩ => (k u).mp p |>.imp fun _ j => j.1⟩
  · intro h
    exact ⟨fun a => ⟨fun j => (h.mp ⟨a,j⟩).imp fun _ p => ⟨j,p⟩,fun ⟨_,j,_⟩ => j⟩,
           fun u => ⟨fun p => (h.mpr ⟨u,p⟩).imp fun _ j => ⟨j,p⟩,fun ⟨_,_,p⟩ => p⟩⟩

/-- Observe just a successful usage result. The sparse representation and
the closure used to compute it are private to a particular walk. -/
def Walk.bill {t} (live : Bool) : Walk D S t → Option Uses
  | .no _ => none
  | .yes g => (g.use live).run.map Sparse.den

theorem Walk.bill_iff {live t u} (w : Walk D S t) :
    w.bill live = some u ↔ Has D.sig S.ctx (S.at_ t) ∧ Admit D S live t u := by
  cases w with
  | no bad => exact iff_of_false (by simp [bill]) fun h => bad ⟨h.1,live,u,h.2⟩
  | yes g => exact ((g.use live).iff_run u).trans (and_iff_right g.has).symm

/-- Infer both data fields from the conclusion of the typing rule.
Only the placed subject and its type survive proof erasure. -/
@[inline] def Walk.derived {t out ty : Expr} (j : Types D.sig S.ctx out ty)
    (eq : out = S.at_ t) (formed : TypeOf D.sig S.ctx ty)
    (use : ∀ live, Paid (Admit D S live t)) : Walk D S t :=
  .yes ⟨out,eq,ty,j,formed,(),use⟩

@[inline] def finish {t out : Expr} (eq : out = S.at_ t) (ans : Answer D.sig S.ctx out) (use : Has D.sig S.ctx out → (live : Bool) → Paid (Admit D S live t)) :
    Walk D S t := match ans with
  | .no bad => .no fun h => bad (eq ▸ h.1)
  | .yes a j u => .derived j eq u (use ⟨a,j⟩)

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
  have typed := j.conv r.join
  obtain ⟨C,E,h,_,_⟩ := (Yuta.Typing.Types.toHead typed n p).pi
  exact ⟨C,E,w,h ▸ typed,h ▸ stableOfSettled n⟩

theorem normalSigma (ok : Ready D.sig) (w : Formed D.sig g) {s b c l r} (u : TypeOf D.sig g s) (p : Join s (.sigma b c l r)) :
    ∃ l' r', Normal D.sig g s (.sigma b c l' r') := by
  obtain ⟨q,n⟩ := reaches (typeSN ok w u)
  obtain ⟨C,E,h,_,_⟩ := (Yuta.Typing.starOf (p.symm.trans q.join) n).sigma
  exact ⟨C,E,w,u,h ▸ q,h ▸ stableOfSettled n⟩

/-! ## One step of the walk for each form of a term -/

section
variable (ok : Ready D.sig) (w : Formed D.sig S.ctx)
include ok w

@[inline] def paidPair {a x y b c A B} (a' : Good D S a) (x' : Good D S x) (y' : Good D S y)
    (shape : Join (S.at_ a) (.sigma b c A B)) (live : Bool) : Paid (Admit D S live (.pack a x y)) :=
  recast (seq (a'.use false) fun _ _ _ => seq (x'.use (Demand.input live b)) fun _ _ eu =>
    seq (y'.use (Demand.input live c)) fun _ _ ev => guardR (givesAt ok w b x'.eq ⟨_,x'.typed⟩) fun _ =>
    guardR (givesAt ok w c y'.eq ⟨_,y'.typed⟩) fun _ =>
    done _ (Demand.pack_den b c eu ev)) fun z => by
    constructor
    · rintro ⟨_,p,_,q,_,r,g,g',e⟩
      unfold yields at e; subst e; exact .usePack shape p q r g g'
    · intro h
      cases h with
      | usePack other p q r g g' =>
        obtain ⟨rfl,rfl,_,_⟩ := (shape.symm.trans other).sigma
        exact ⟨_,p,_,q,_,r,g,g',rfl⟩

omit ok w in
def univW (l : Nat) : Walk D S (.univ l) :=
  .derived (Origin.types (.univ (l := l))) (by unfold Scope.at_; rw [place]) ⟨_,.univ⟩ fun _ =>
    recast (done .none Sparse.denNone) fun z => ⟨fun e => by unfold yields at e; subst e; exact .useUniv,fun h => by cases h; rfl⟩

omit ok w in
def varW (k : Known D S) (i : Nat) : Walk D S (.var i) := match e : k.cells[i]? with
  | some c =>
    have t := k.typed i c e
    have l : i < S.names.length := k.length ▸ (List.getElem?_eq_some_iff.mp e).choose
    .derived t.2.2.1 (by unfold Scope.at_; rw [place]; exact t.2.1.symm) t.2.2.2 fun _ =>
      recast (done (.one i) (Sparse.denOne i)) fun z => ⟨fun e => by unfold yields at e; subst e; exact .useVar l,fun h => by cases h; rfl⟩
  | none => .no fun ⟨_,_,_,h⟩ => by
    cases h with | useVar h => rw [List.getElem?_eq_none_iff,k.length] at e; omega

/- `A` is `S.at_ a`, already computed: the walk never puts the bodies in place again. -/
def piW {k b a e A} (eq : A = S.at_ a) {l : Nat} (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a)) (e' : Good D (S.bind ⟨b,A⟩) e)
    {r} (j' : Types D.sig (S.bind ⟨b,A⟩).ctx e'.out (.univ r)) : Walk D S (.pi k b a e) :=
  .derived (Origin.types (.pi (k := k) j j')) (by subst eq; rw [atPi,e'.eq]) ⟨_,.univ⟩ fun _ =>
      recast (guardR (asksR ok w ⟨b,A⟩ ⟨l,j⟩) fun _ => seq (use false) fun _ _ _ => seq (e'.use false) fun _ _ _ => done .none Sparse.denNone) (by
        subst eq
        exact fun z => ⟨fun ⟨q,_,p,_,p',e⟩ => by unfold yields at e; subst e; exact .usePi q p p',fun h => by cases h with | usePi q p p' => exact ⟨q,_,p,_,p',rfl⟩⟩)

def sigmaW {b c a e A} (eq : A = S.at_ a) {l : Nat} (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a)) (e' : Good D (S.bind ⟨b,A⟩) e)
    {r} (j' : Types D.sig (S.bind ⟨b,A⟩).ctx e'.out (.univ r)) : Walk D S (.sigma b c a e) :=
  .derived (Origin.types (.sigma (c := c) j j')) (by subst eq; rw [atSigma,e'.eq]) ⟨_,.univ⟩ fun _ =>
      recast (guardR (asksR ok w ⟨b,A⟩ ⟨l,j⟩) fun _ => guardR (asksR ok (g := ⟨b,A⟩::S.ctx) (formedOn w ⟨l,j⟩) ⟨c,e'.out⟩ ⟨_,j'⟩) fun _ =>
        seq (use false) fun _ _ _ => seq (e'.use false) fun _ _ _ => done .none Sparse.denNone) (by
        have o := e'.eq
        generalize e'.out = E at o ⊢
        subst eq o
        exact fun z => ⟨fun ⟨q,q',_,p,_,p',e⟩ => by unfold yields at e; subst e; exact .useSigma q q' p p',
         fun h => by cases h with | useSigma q q' p p' => exact ⟨q,q',_,p,_,p',rfl⟩⟩)

def closeR (live : Bool) (S : Scope) (k : Calls) (b : Mode) (s : Sparse) (v : Uses) (e : v = s.den) :
    Decidable (Demand.closure live S k b v) :=
  whenR fun _ => both (by subst e; infer_instance) fun _ => whenR fun _ => by
    subst e; exact Sparse.denTail s ▸ captureR S.frame s.tail

@[inline] def lamW {k b a e A} (eq : A = S.at_ a) {l : Nat} (j : Types D.sig S.ctx A (.univ l))
    (use : (live : Bool) → Paid (Admit D S live a))
    (e' : Good D (S.bind ⟨b,A⟩) e) : Walk D S (.lam k b a e) :=
  .derived (Origin.types (.lam (k := k) j e'.typed)) (by subst eq; rw [atLam,e'.eq])
      (by obtain ⟨_,this⟩ := e'.formed; exact ⟨_,.pi j this⟩) fun live =>
      recast (guardR (asksR ok w ⟨b,A⟩ ⟨l,j⟩) fun _ => seq (use false) fun _ _ _ => seq (e'.use live) fun v' v e =>
        guardR (closeR live S k b v' v e) fun _ => done v'.tail ((Sparse.denTail _).trans (congrArg tail e.symm))) (by
        subst eq
        exact fun z => ⟨fun ⟨q,_,p,_,p',c,e⟩ => by unfold yields at e; subst e; exact .useLam q p p' c,
         fun h => by cases h with | useLam q p p' c => exact ⟨q,_,p,_,p',c,rfl⟩⟩)

@[inline] def redexW {k b a e x A X} (eq : A = S.at_ a) (eq' : X = S.at_ x) (ty : TypeOf D.sig S.ctx A) (j : Types D.sig S.ctx X A)
    (use : (live : Bool) → Paid (Admit D S live a)) (use' : (live : Bool) → Paid (Admit D S live x))
    (e' : Good D (S.put b X) e) : Walk D S (.app (.lam k b a e) x) :=
  .derived e'.typed (by subst eq'; rw [atRedex,e'.eq]) e'.formed fun live =>
      recast (guardR (asksR ok w ⟨b,A⟩ ty) fun _ => guardR (givesR ok w b (x := X) ⟨_,j⟩) fun _ => seq (use false) fun _ _ _ =>
        seq (use' (Demand.input live b)) fun _ _ ev => seq (e'.use live) fun _ u eu =>
        guardR (c := Demand.substitution live b u) (whenR fun _ => by subst_vars; infer_instance) fun _ => done _ (Demand.redex_den b ev eu)) (by
        subst eq eq'
        exact fun z => ⟨fun ⟨q,g,_,p,_,p',_,r,c,e⟩ => by unfold yields at e; subst e; exact .redex q ty j g p p' r c,
         fun h => by
          cases h with
          | useRedex q _ _ g p p' r c => exact ⟨q,g,_,p,_,p',_,r,c,rfl⟩
          | useApp no => cases no⟩)

@[inline] def splitW [cv : Conversion] {x m t b c A B} (x' : Good D S x) (j : Types D.sig S.ctx x'.out (.sigma b c A B)) (ty : TypeOf D.sig S.ctx (.sigma b c A B))
    (t' : Good D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t) : Sorted D (S.bind (.index (.sigma b c A B))) m → Walk D S (.split x m t)
  | .no bad => .no fun h => bad ((fineSplit ok w h).2.2 (x'.eq ▸ j) ty).1
  | .yes m' _ l n => finish (out := .split x'.out m'.out t'.out)
      (by rw [atSplit (.index (.sigma b c A B)) ⟨b,A⟩ ⟨c,B⟩,x'.eq,m'.eq,t'.eq])
      (splitAnswer ok w j ty (.yes l n) t'.ans) fun h live =>
      recast (seq (x'.use live) fun _ _ eu => seq (m'.use false) fun _ _ _ => seq (t'.use live) fun _ v ev =>
        guardR (c := Demand.fields live b c v) (whenR fun _ => by subst_vars; infer_instance) fun _ => done _ (Demand.split_den eu ev)) fun z =>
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
  | [],_,.nil => recast (done .none Sparse.denNone) fun z => ⟨fun e => by unfold yields at e; subst e; exact .useNil,fun h => by cases h; rfl⟩
  | [],_,.cons _ _ | _::_,_,.nil => impossible fun _ h => nomatch h
  | b::ms,_,.cons x xs => recast (seq (x.use (Demand.input live b)) fun _ _ eu => guardR (givesAt ok w b x.eq ⟨_,x.typed⟩) fun _ =>
      seq (handsR ok w live ms xs) fun _ _ ev => done _ (Demand.argument_den b eu ev)) fun z =>
      ⟨fun ⟨_,p,g,_,r,e⟩ => by unfold yields at e; subst e; exact .useCons p g r,fun h => by cases h with | useCons p g r => exact ⟨_,p,g,_,r,rfl⟩⟩

theorem growAny {key : String} {m m' : Expr} {fs : List Field} {bits : List Bool} {s s' o : Branch} (r : s.recursive = s'.recursive)
    (h : Yuta.Term.grow key m s fs bits = .ok o) : ∃ o', Yuta.Term.grow key m' s' fs bits = .ok o' ∧ o'.recursive = o.recursive := by
  induction fs generalizing bits s s' with
  | nil => cases bits <;> simp [Yuta.Term.grow,throw] at h ⊢; subst h; exact r.symm
  | cons f fs ih =>
    cases bits with
    | nil => simp [Yuta.Term.grow,throw] at h
    | cons b bs =>
      cases b with
      | false => rw [Yuta.Term.grow] at h ⊢; exact ih (by simp [Branch.push,r]) h
      | true => cases f with
        | stored => rw [Yuta.Term.grow] at h; contradiction
        | child => rw [Yuta.Term.grow] at h ⊢; exact ih (by simp [Branch.push,r]) h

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
  | (r,j)::rs,bits::p,_,.cons x xs => recast (seq (Yuta.Decision.Total.Real.lookup (branchScope n k [] r bits (.univ 0)).toOption) fun _ s _ => seq (x.use live) fun u' u _ =>
      seq (branchesR live n k rs p xs) fun ps' ps _ => done (x := (s.recursive,u)::ps) ((s.recursive,u')::ps') (by subst_vars; rfl)) fun z =>
      ⟨fun ⟨_,s,_,a,_,b,e⟩ => by unfold yields at e; subst e; exact .useBranch (Yuta.Decision.Total.fromSome s) a b,
       fun h => by
        cases h with
        | useBranch s a b =>
          obtain ⟨o,s',e⟩ := scopeAny (qs' := []) (m' := .univ 0) s
          exact ⟨o,by unfold found; rw [s']; rfl,_,a,_,b,by rw [e]; rfl⟩⟩
where none' {cs : Cases} (e : cs = []) : Via denPlans (Branches D S live n k cs) :=
  recast (done (x := []) [] rfl) fun z => by subst e; exact ⟨fun e => by unfold yields at e; subst e; exact .useEmpty,fun h => by cases h; rfl⟩

section
variable (ok : Ready D.sig) (w : Formed D.sig S.ctx)
include ok w

@[specialize cv] def famW [cv : Conversion] (k : String) {xs : List Expr} : Goods D S xs → Walk D S (.fam k xs)
  | .no bad => .no fun h => bad (fineFam h)
  | .yes ws =>
    match key : D.sig.find k with
    | none => .no fun h => by
      have j := h.1; rw [atFam] at j
      obtain ⟨_,o⟩ := j.origin
      cases o with | fam f => rw [key] at f; contradiction
    | some f => finish (out := .fam k (outs ws)) (by rw [atFam,outsEq])
        (familyAt ok w key _ (answers ws)) fun _ live =>
      recast (seq (handsR ok w false (f.shape.indices.map fun _ => .index) ws) fun _ _ _ =>
        guardR (filledAt ok w (outsEq ws) (allHas ws) (D.need k)) fun _ => done .none Sparse.denNone) fun z =>
        ⟨fun ⟨_,h,q,e⟩ => by unfold yields at e; subst e; exact .useFam key h q,
         fun h => by cases h with | useFam f h q => cases key.symm.trans f; exact ⟨_,h,q,rfl⟩⟩

@[inline] def introW [cv : Conversion] {k i xs f r} (key : D.sig.find k = some f) (tag : f.shape.rows[i]? = some r)
    (ws : Each (Good D S) xs) : Walk D S (.intro k i xs) :=
  finish (out := .intro k i (outs ws)) (by rw [atIntro,outsEq])
      (constructorAt ok w key tag _ (answers ws)) fun _ live =>
    recast (seq (handsR ok w live ((r.fields.map (Field.binding k)).map Binder.mode) ws) fun u' _ eu =>
      guardR (filledAt ok w (outsEq ws) (allHas ws) (D.need k)) fun _ => done u' eu.symm) fun z =>
      ⟨fun ⟨_,h,q,e⟩ => by unfold yields at e; subst e; exact .useIntro key tag h q,
       fun h => by
        cases h with
        | useIntro f r h q => cases key.symm.trans f; cases tag.symm.trans r; exact ⟨_,h,q,rfl⟩⟩

@[inline] def elimW [cv : Conversion] (k : String) (p : Routes) {m x : Expr} {bs : List Expr}
    (ws : Each (Good D S) bs) (x' : Good D S x) : Walk D S m → Walk D S (.elim k p m bs x)
  | .no bad => .no fun h => bad (fineElim h).1
  | .yes m' =>
    match key : D.sig.find k with
    | none => .no fun h => by
      have j := h.1; rw [atElim] at j
      obtain ⟨_,o⟩ := j.origin
      cases o with | elim found => rw [key] at found; contradiction
    | some f => finish (out := .elim k p m'.out (outs ws) x'.out) (by rw [atElim,outsEq,m'.eq,x'.eq])
        (elimAt ok w key p _ _ _ m'.ans (answers ws) x'.ans) fun typed live =>
      recast (seq (m'.use false) fun _ _ _ => seq (x'.use live) fun _ _ eu =>
        seq (branchesR live f.params k f.shape.rows.zipIdx p ws) fun _ _ ep =>
        done _ (Demand.elim_den eu ep)) fun z => by
        obtain ⟨_,_,_,⟨found,lp,lb,_,_,_,_⟩,_⟩ := typed.choose_spec.elimination
        cases key.symm.trans found
        rw [outsEq,List.length_map] at lb
        exact ⟨fun ⟨_,a,_,b,_,c,e⟩ => by unfold yields at e; subst e; exact .useElim key lp lb a b c,
          fun h => by cases h with | useElim f _ _ a b c => cases key.symm.trans f; exact ⟨_,a,_,b,_,c,rfl⟩⟩
end

/-! ## The walk -/

namespace WalkWith
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Mode)
variable {D : Fams} {S : Scope} {s : Sig} {t : Expr}

open Surface.Machine.Direct
variable {emit : Bool}

@[inline] def Checked.forget : Checked emit D S t → Yuta.Admission.Walk D S t
  | .yes v => .yes v.good
  | .no bad => .no bad

/-- Checking alone stores Good directly. Emission delays the fragment until the
consumer has also checked the expected type and the usage budget. -/
@[inline] def attach (w : Yuta.Admission.Walk D S t)
    (make : emit = true → Has D.sig S.ctx (S.at_ t) → Output D.sig S t) :
    Checked emit D S t :=
  match w with
  | .no bad => .no bad
  | .yes info => .yes (by
      cases emit
      · exact info
      · exact (info.withPayload (Thunk.mk fun _ => make rfl info.has) : Visit D S t))

abbrev Fields (D : Fams) (S : Scope) (xs : List Expr) := Each (Output D.sig S) xs

inductive Batch (emit : Bool) (D : Fams) (S : Scope) (xs : List Expr) where
  | no (bad : ¬ ∀ x ∈ xs, Yuta.Admission.Fine D S x)
  | yes (infos : Each (Good D S) xs)
      (extra : if emit then Fields D S xs else PUnit)

-- No expanded indices or code list in the checking projection.
@[inline] def combine {x : Expr} {xs : List Expr} (v : Checked emit D S x)
    (rest : Batch emit D S xs) : Batch emit D S (x::xs) :=
    match v with
    | .no bad => .no fun h => bad (h _ (List.mem_cons_self ..))
    | .yes info =>
      match rest with
      | .no bad => .no fun h => bad fun y e => h y (List.mem_cons_of_mem _ e)
      | .yes ws more =>
        .yes (.cons info.good ws) (by
          cases emit
          · exact PUnit.unit
          · change Visit D S x at info
            change Fields D S xs at more
            exact (Each.cons info.code.get more : Fields D S (x::xs)))

@[specialize emit cv] def applyW [cv : Conversion] (ok : Ready D.sig) (n : Known D S) {f x}
    (no : IsLambda f = false) : Checked emit D S f → Checked emit D S x → Checked emit D S (.app f x)
  | .no bad,_ => .no fun h => bad (fineApp no h).1
  | _,.no bad => .no fun h => bad (fineApp no h).2
  | .yes left,.yes right =>
    let f' := left.good
    let x' := right.good
    let eq : .app f'.out x'.out = S.at_ (.app f x) := by rw [atApp no,f'.eq,x'.eq]
    applyWith ok n.formed f'.ans x'.ans (fun bad => .no fun h => bad (eq ▸ h.1)) fun {k b A} B fn j u =>
      attach (.derived j.types eq u fun live =>
        recast (seq (f'.use live) fun _ _ eu => seq (x'.use (Demand.input live b)) fun _ _ ev =>
          guardR (givesAt ok n.formed b x'.eq ⟨_,x'.typed⟩) fun _ =>
          done _ (Demand.app_den b eu ev)) fun z => by
          have hd : Types D.sig S.ctx (S.at_ f) (.pi k b A B) := f'.eq ▸ fn
          constructor
          · rintro ⟨_,p,_,q,g,e⟩
            unfold yields at e; subst e; exact .useApp no hd p q g
          · intro h
            cases h with
            | useRedex => cases no
            | useApp _ other p q g =>
              cases (Yuta.Typing.typeUnique hd other).pi.2.1
              exact ⟨_,p,_,q,g,rfl⟩) fun on _ =>
        Surface.Machine.Direct.app no (f'.eq ▸ fn : Types D.sig S.ctx (S.at_ f) (.pi k b A B))
          (left.full on).code.get (right.full on).code

private def emptyFields : Fields D S [] := .nil
abbrev Written (D : Fams) (S : Scope) (t : Expr) := Output D.sig S t

private def writeAbsent (h : erased t) : Written D S t :=
  absent _ _ _ h

private def writeVar (i : Nat) : Written D S (.var i) :=
  slot _ _ i

private def writeLam {k b a e A} (_ok : Tidy D.sig) (_eq : A = S.at_ a)
    (y : Visit D (S.bind ⟨b,A⟩) e) : Written D S (.lam k b a e) :=
  by subst A; exact lam y.code.get

private def writeRedex {k b a e x X} (eq : X = S.at_ x)
    (y : Visit D (S.put b X) e) (v : Visit D S x) : Written D S (.app (.lam k b a e) x) :=
  by
    subst X
    exact redex y.code.get v.code

private def writePair {a x y b c A E} (j : Join (S.at_ a) (.sigma b c A E))
    (u : Visit D S x) (v : Visit D S y) : Written D S (.pack a x y) :=
  Surface.Machine.Direct.pack j u.code.get v.code.get

private def writeSplit {x m t b c A B} (_ok : Tidy D.sig) (_j : Types D.sig S.ctx (S.at_ x) (.sigma b c A B))
    (u : Visit D S x) (v : Visit D ((S.bind ⟨b,A⟩).bind ⟨c,B⟩) t) : Written D S (.split x m t) :=
  Surface.Machine.Direct.unpack _j u.code.get v.code.get

private def writeNode {k i xs f row} (found : D.sig.find k = some f) (tag : f.shape.rows[i]? = some row)
    (cs : Fields D S xs) : Written D S (.intro k i xs) :=
  node found tag cs

private def writeElim {k p m bs x} (_h : Has D.sig S.ctx (S.at_ (.elim k p m bs x)))
    (cs : Fields D S bs) (u : Visit D S x) : Written D S (.elim k p m bs x) :=
  Surface.Machine.Direct.elim cs u.code.get


-- Shared walk recursion
@[inline] private def packW [cv : Conversion] (ok : Ready D.sig) (w : Formed D.sig S.ctx) {a x y}
    (ty : Good D S a) {l} (j : Types D.sig S.ctx ty.out (.univ l))
    (u : View emit D S x) (v : View emit D S y) : Checked emit D S (.pack a x y) :=
  let eq : Expr.pack ty.out u.good.out v.good.out = S.at_ (.pack a x y) := by rw [atPack,ty.eq,u.good.eq,v.good.eq]
  packAt ok w j _ (reaches (rawSN ok w j)) u.good.ans v.good.ans
    (fun bad => .no fun h => bad (eq ▸ h.1)) fun {b c A B} shape typed formed =>
      let shared : Join (S.at_ a) (.sigma b c A B) := ty.eq ▸ shape
      attach (.derived typed.types eq formed (paidPair ok w ty u.good v.good shared)) fun on _ =>
        writePair shared (u.full on) (v.full on)

def Batch.forget {xs} : Batch emit D S xs → Goods D S xs
  | .yes infos _ => .yes infos
  | .no bad => .no bad

-- Thread the table through siblings, retaining the same field multiplicity.
@[specialize emit] def batch {σ : Type} : (xs : List Expr) →
    (∀ x ∈ xs, σ → Checked emit D S x × σ) → σ → Batch emit D S xs × σ
  | [],_,st => (.yes .nil (by
      cases emit
      · exact PUnit.unit
      · exact (emptyFields : Fields D S [])), st)
  | x::xs,f,st =>
    let a := f x (List.mem_cons_self ..) st
    let b := batch xs (fun y h => f y (List.mem_cons_of_mem x h)) a.2
    (combine a.1 b.1,b.2)

-- The pure projection of the same field traversal is used in proofs.
def collect (xs : List Expr) (f : ∀ x ∈ xs, Checked emit D S x) : Batch emit D S xs :=
  (batch xs (fun x h s => (f x h,s)) ()).1

private theorem collect_cons (x : Expr) (xs : List Expr) (f : ∀ y ∈ x::xs, Checked emit D S y) :
    collect (x::xs) f = combine (f x (List.mem_cons_self ..))
      (collect xs (fun y h => f y (List.mem_cons_of_mem x h))) := by
  unfold collect
  rw [batch]

@[inline] def fieldsOf {xs : List Expr} (on : emit = true)
    (more : if emit then Fields D S xs else PUnit) : Fields D S xs := by
  subst emit; exact more

/-- Independent requests share a cache, but neither request takes the
other's answer. The order here is a scheduling choice. -/
@[inline] def siblings {σ A B C : Type} (left : σ → A × σ) (right : σ → B × σ)
    (finish : A → B → C) (st : σ) : C × σ :=
  let a := left st
  let b := right a.2
  let answer := finish a.1 b.1
  (answer,b.2)

@[inline] def siblings3 {σ A B C R : Type} (a : σ → A × σ) (b : σ → B × σ)
    (c : σ → C × σ) (finish : A → B → C → R) (st : σ) : R × σ :=
  let x := a st
  siblings b c (finish x.1) x.2

/-- A domain must be a type even when it will be erased. -/
@[inline] def domain {R : Scope} (ok : Ready D.sig) (ctx : Formed D.sig R.ctx) {a t : Expr}
    (w : Checked emit D R a)
    (need : Fine D S t → TypeOf D.sig R.ctx (R.at_ a) ∧ Fine D R a)
    (next : ∀ (A : Good D R a) (l : Nat), Types D.sig R.ctx A.out (.univ l) →
      Checked emit D S t) : Checked emit D S t :=
  match w.forget.sorted ok ctx with
  | .no bad => .no fun h => bad (need h)
  | .yes A _ l j => next A l j

/-- A binder's second premise can only be requested in the context
constructed by the first. Only the first premise threads outer state. -/
@[inline] def binder {σ : Type} (ok : Ready D.sig) (n : Known D S)
    {a e t : Expr} (b : Mode) (first : σ → Checked emit D S a × σ)
    (need : Fine D S t → TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a)
    (body : ∀ {R}, Known D R → Checked emit D R e)
    (next : ∀ (A : Good D S a) (l : Nat), Types D.sig S.ctx A.out (.univ l) →
      Checked emit D (S.bind ⟨b,A.out⟩) e → Checked emit D S t)
    (st : σ) : Checked emit D S t × σ :=
  let u := first st
  (domain ok n.formed u.1 need (fun A l j => next A l j (body (n.bind ok ⟨b,A.out⟩ ⟨l,j⟩))),u.2)

/-- Π and Σ ask for a sort in both positions. The type of the second
premise determines where the second sort is demanded. -/
@[inline] def formation {σ : Type} (ok : Ready D.sig) (n : Known D S)
    {a e t : Expr} (b : Mode) (first : σ → Checked emit D S a × σ)
    (need : Fine D S t → (TypeOf D.sig S.ctx (S.at_ a) ∧ Fine D S a) ∧
      (TypeOf D.sig (S.bind ⟨b,S.at_ a⟩).ctx ((S.bind ⟨b,S.at_ a⟩).at_ e) ∧ Fine D (S.bind ⟨b,S.at_ a⟩) e))
    (body : ∀ {R}, Known D R → Checked emit D R e)
    (finish : ∀ {A}, A = S.at_ a → ∀ {l}, Types D.sig S.ctx A (.univ l) →
      ((live : Bool) → Paid (Admit D S live a)) → ∀ (v : Good D (S.bind ⟨b,A⟩) e)
        {r}, Types D.sig (S.bind ⟨b,A⟩).ctx v.out (.univ r) → Walk D S t)
    (er : erased t) (st : σ) : Checked emit D S t × σ :=
  binder ok n b first (fun h => (need h).1) body (fun a' l j v =>
    domain ok (formedOn n.formed ⟨l,j⟩) v (fun h => by rw [a'.eq]; exact (need h).2)
      fun e' _ k => attach (finish a'.eq j a'.use e' k) fun _ _ => writeAbsent er) st

@[inline] def regular [cv : Conversion] {σ : Type} (ok : Ready D.sig) (n : Known D S) {f x : Expr}
    (h : IsLambda f = false)
    (go : ∀ y, sizeOf y < sizeOf (.app f x : Expr) → σ → Checked emit D S y × σ)
    (st : σ) : Checked emit D S (.app f x) × σ :=
  siblings (go f (by simp_wf; omega)) (go x (by simp_wf; omega)) (applyW ok n h) st

-- Only children in the same scope exchange state. Under a binder or a
-- substitution the caller supplies a computation at the new Known index.
@[specialize emit cv] def rule [cv : Conversion] {σ : Type} (emit : Bool) (ok : Ready D.sig)
    (n : Known D S) : (t : Expr) →
    (∀ x, sizeOf x < sizeOf t → σ → Checked emit D S x × σ) →
    (∀ {R : Scope}, Known D R → ∀ x, sizeOf x < sizeOf t → Checked emit D R x) →
    σ → Checked emit D S t × σ
  | .univ l,_,_,st =>
    let answer : Checked emit D S (.univ l) :=
      attach (univW l) fun _ _ => writeAbsent (t := .univ l) trivial
    (answer,st)
  | .var i,_,_,st =>
    let answer : Checked emit D S (.var i) :=
      attach (varW n i) fun _ _ => writeVar i
    (answer,st)
  | .global _,_,_,st =>
    let answer : Checked emit D S (.global _) :=
      .no fun ⟨_,_,_,h⟩ => nomatch h
    (answer,st)
  | .pi k b a e,go,under,st =>
    formation ok n (e := e) b (go a (by simp_wf; omega)) finePi
      (fun m => under m e (by simp_wf; omega)) (piW ok n.formed) trivial st
  | .sigma b c a e,go,under,st =>
    formation ok n (e := e) b (go a (by simp_wf; omega)) fineSigma
      (fun m => under m e (by simp_wf; omega)) (sigmaW ok n.formed) trivial st
  | .fam k xs,go,_,st =>
    let fields := batch xs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) st
    let answer : Checked emit D S (.fam k xs) :=
      attach (famW ok n.formed k fields.1.forget) fun _ _ => writeAbsent (t := .fam k xs) trivial
    (answer,fields.2)
  | .lam k b a e,go,under,st =>
    binder ok n (e := e) b (go a (by simp_wf; omega)) (fun h => (fineLam h).1)
      (fun m => under m e (by simp_wf; omega)) (fun a' _ j body =>
        match body with
        | .no bad => .no fun h => bad (by rw [a'.eq]; exact (fineLam h).2)
        | .yes body =>
          attach (lamW ok n.formed a'.eq j a'.use body.good) fun on _ =>
            writeLam ok.tidy a'.eq (body.full on)) st
  | .app f x,go,under,st => by
    cases f
    case lam k b a e =>
      exact
        siblings (go a (by simp_wf; omega)) (go x (by simp_wf; omega)) (fun a₁ x₁ =>
          domain ok n.formed a₁ (fun h => (fineRedex h).1) fun a' l j =>
            match x₁ with
            | .no bad => .no fun h => bad (fineRedex h).2.1.2
            | .yes x' =>
              match against ok n.formed (a := a'.out) ⟨l,j⟩ x'.good.ans with
              | .isFalse bad => .no fun h => bad (x'.good.eq ▸ a'.eq ▸ (fineRedex h).2.1.1)
              | .isTrue v =>
                match under (n.put (m := b) v ⟨l,j⟩) e (by simp_wf; omega) with
                | .no bad => .no fun h => bad (by rw [x'.good.eq]; exact (fineRedex h).2.2)
                | .yes body =>
                  attach (redexW ok n.formed a'.eq x'.good.eq ⟨l,j⟩ v a'.use x'.good.use body.good) fun on _ =>
                    writeRedex x'.good.eq (body.full on) (x'.full on)) st
    all_goals exact regular ok n rfl go st
  | .pack a x y,go,_,st =>
    siblings3 (go x (by simp_wf; omega)) (go y (by simp_wf; omega))
        (go a (by simp_wf; omega)) (fun x₁ y₁ a₁ =>
      match x₁,y₁ with
      | .no bad,_ => .no fun h => bad (finePack h).2.1
      | _,.no bad => .no fun h => bad (finePack h).2.2
      | .yes u,.yes v =>
        domain ok n.formed a₁ (fun h => (finePack h).1) fun ty _ j => packW ok n.formed ty j u v) st
  | .split x m t,go,under,st =>
    let x₁ := go x (by simp_wf; omega) st
    let answer : Checked emit D S (.split x m t) :=
      match x₁.1 with
      | .no bad => .no fun h => bad (fineSplit ok n.formed h).1
      | .yes x' =>
        match opens ok n.formed x'.good.ans with
        | .no bad => .no fun h => bad (x'.good.eq ▸ (fineSplit ok n.formed h).2.1)
        | .yes b c A B j ty _ =>
          match under (n.bindPair ok ty) t (by simp_wf; omega) with
          | .no bad => .no fun h => bad ((fineSplit ok n.formed h).2.2 (x'.good.eq ▸ j) ty).2
          | .yes y =>
            attach (splitW ok n.formed x'.good j ty y.good
              ((under (n.bind ok (.index _) ty) m (by simp_wf; omega)).forget.sorted ok (formedOn n.formed ty))) fun on _ =>
              writeSplit ok.tidy (x'.good.eq ▸ j : Types _ _ _ (.sigma b c A B)) (x'.full on) (y.full on)
    (answer,x₁.2)
  | .intro k i xs,go,_,st =>
    let fields := batch xs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) st
    let answer : Checked emit D S (.intro k i xs) :=
      match fields.1 with
      | .no bad => .no fun h => bad (fineIntro h)
      | .yes ws more =>
        match key : D.sig.find k with
        | none => .no fun h => by
          obtain ⟨_,_,_,ad⟩ := h
          cases ad with | useIntro found => rw [key] at found; contradiction
        | some f =>
          match tag : f.shape.rows[i]? with
          | none => .no fun h => by
            obtain ⟨_,_,_,ad⟩ := h
            cases ad with
            | useIntro found row => cases key.symm.trans found; rw [tag] at row; contradiction
          | some _ => attach (introW ok n.formed key tag ws) fun on _ =>
              writeNode key tag (fieldsOf on more)
    (answer,fields.2)
  | .elim k p m bs x,go,_,st =>
    siblings3 (batch bs (fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)))
        (go x (by simp_wf; omega)) (go m (by simp_wf; omega)) (fun fields x₁ m₁ =>
      match fields,x₁ with
      | .no bad,_ => .no fun h => bad (fineElim h).2.1
      | _,.no bad => .no fun h => bad (fineElim h).2.2
      | .yes ws more,.yes u =>
        attach (elimW ok n.formed k p ws u.good m₁.forget) fun on valid =>
          writeElim valid (fieldsOf on more) (u.full on)) st

/-- A single step is exact for every query implying the prerequisites of a
walk. The child certificates suffice even when the callbacks reuse answers
or thread state. No condition on cache contents or evaluation order. -/
theorem rule_iff [cv : Conversion] {σ : Type} (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr)
    (go : ∀ x, sizeOf x < sizeOf t → σ → Checked e D S x × σ)
    (under : ∀ {R : Scope}, Known D R → ∀ x, sizeOf x < sizeOf t → Checked e D R x)
    (st : σ) (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop)
    (needs : Judgment D S t ask → Fine D S t) :
    (rule e ok n t go under st).1.forget.observes ask ↔ Judgment D S t ask :=
  (Walk.exact_iff ask).mpr needs _

/-- Pure instantiation of the state-threading rule. The arguments are
requests in the child's own context, including substitution at a redex. -/
@[inline] def inferStep [cv : Conversion] (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr)
    (child : Requests (M := Known D) (fun {R} _ x => Checked e D R x) t) :=
  (rule e ok n t (fun x h _ => (child n x h,())) child ()).1

@[specialize emit cv] def project [cv : Conversion] (emit : Bool) (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) : Checked emit D S t :=
  descend (M := Known D) (A := fun {R} _ x => Checked emit D R x) (inferStep emit ok) n t

theorem project_step [cv : Conversion] (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    project e ok n t = (rule e ok n t (fun x _ _ => (project e ok n x,()))
      (fun m x _ => project e ok m x) ()).1 := by
  unfold project
  rw [descend]
  rfl

/-- The same indexed step defines execution and its graph. Both directions
hold for the written demand and placed type together, including emission. -/
theorem graph_joint_iff [cv : Conversion] (e : Bool) (ok : Ready D.sig) (m : Known D S) (t a : Expr)
    (live : Bool) (u : Uses) :
    (∃ v : Checked e D S t,
      descend.Graph (M := Known D) (A := fun {R} _ x => Checked e D R x) (inferStep e ok) m t v ∧
        v.forget.observes (fun ty use => ty a ∧ use live u)) ↔
    Types D.sig S.ctx (S.at_ t) a ∧ Admit D S live t u := by
  simp only [descend.graph_iff,exists_eq_left]
  exact Walk.joint_iff _ _ _ _

/-- Instantiating the comparison procedure cannot change the graph's
answer, including a rejection, the two lazy bills and delayed output. -/
theorem project_conversion (c c' : Conversion) (e : Bool) (ok : Ready D.sig)
    (m : Known D S) (t : Expr) :
    project (cv := c) e ok m t = project (cv := c') e ok m t := by
  rw [Subsingleton.elim c c']

/-- The very same step gives an executable sparse witness for the
declarative typing and usage judgments. No graph is built at runtime. -/
@[inline] def projectDemand [cv : Conversion] (e : Bool) (ok : Ready D.sig)
    (m : Known D S) (t : Expr) {a} (ty : TypeOf D.sig S.ctx a) (live : Bool) :
    Paid (fun u => Types D.sig S.ctx (S.at_ t) a ∧ Admit D S live t u) :=
  (descend.realize (M := Known D) (A := fun {R} _ x => Checked e D R x) (inferStep e ok) m t
    (q := fun v u => v.forget.observes (fun typed use => typed a ∧ use live u))
    (den := Sparse.den) (fun v _ => v.forget.demand ok m ty live)).recast
    (graph_joint_iff e ok m t a live)

/-- Composition erases to one projection and its selected observation. -/
theorem projectDemand_run [cv : Conversion] (e : Bool) (ok : Ready D.sig)
    (m : Known D S) (t : Expr) {a} (ty : TypeOf D.sig S.ctx a) (live : Bool) :
    (projectDemand e ok m t ty live).run =
      ((project e ok m t).forget.demand ok m ty live).run := rfl

/-- For an admitted source, projecting a bill and checking the placed
type agree, including on failure. The right hand side is a specification,
not a second pass used by the executable. -/
theorem projectDemand_inferType [cv : Conversion] (e : Bool) (ok : Ready D.sig)
    (m : Known D S) (t : Expr) {a} (ty : TypeOf D.sig S.ctx a) (live : Bool)
    {u : Uses} (use : Admit D S live t u) :
    (projectDemand e ok m t ty live).run.map Sparse.den = some u ↔
      @decide _ (against ok m.formed ty (Yuta.Typing.inferType ok m.formed (S.at_ t))) = true := by
  letI := against ok m.formed ty (Yuta.Typing.inferType ok m.formed (S.at_ t))
  rw [Yuta.Decision.Total.Via.iff_run, decide_eq_true_iff]
  exact and_iff_left use

/-- Induction on the executable rule, including refusals. A child hypothesis
is available under any known substitution, not just the parent's scope. -/
theorem project.induct [cv : Conversion] {e : Bool} (ok : Ready D.sig)
    (motive : ∀ {R}, Known D R → ∀ x, Checked e D R x → Prop)
    (localStep : ∀ {R} (m : Known D R) t
      (child : Requests (M := Known D) (fun {T} _ x => Checked e D T x) t),
      (∀ {T} (k : Known D T) x h, motive k x (child k x h)) →
      motive m t (inferStep e ok m t child))
    (n : Known D S) (t : Expr) : motive n t (project e ok n t) := by
  have proof := (descend.graph_iff (M := Known D) (A := fun {R} _ x => Checked e D R x)
    (inferStep e ok) n t (project e ok n t)).mpr rfl
  exact descend.Graph.rec (M := Known D) (A := fun {R} _ x => Checked e D R x) (node := inferStep e ok) (motive := fun {_} m y w _ => motive m y w)
    (fun m y child _ ih => localStep m y child ih) proof

theorem batch_pure {σ : Type} (st : σ) (xs : List Expr) (f : ∀ x ∈ xs, Checked emit D S x) :
    batch xs (fun x h s => (f x h,s)) st = (collect xs f,st) := by
  induction xs with
  | nil => cases emit <;> rfl
  | cons x xs ih => simp only [batch,collect_cons,ih]

theorem batch_result {σ : Type} (xs : List Expr)
    (go : ∀ x ∈ xs, σ → Checked emit D S x × σ)
    (child : ∀ x ∈ xs, Checked emit D S x)
    (same : ∀ x h s, (go x h s).1 = child x h) (st : σ) :
    (batch xs go st).1 = collect xs child := by
  induction xs generalizing st with
  | nil => cases emit <;> rfl
  | cons x xs ih =>
    simp only [batch,collect_cons,same]
    exact congrArg _ (ih _ _ (fun y h s => same y (List.mem_cons_of_mem x h) s) _)

/-- Only the answers are observable. Even a state that records the complete
history of the walk need not be equal before and after a premise. -/
theorem rule_result [cv : Conversion] {σ : Type} (e : Bool) (ok : Ready D.sig) (n : Known D S) (t : Expr)
    (go : ∀ x, sizeOf x < sizeOf t → σ → Checked e D S x × σ)
    (child : Requests (M := Known D) (fun {R} _ x => Checked e D R x) t)
    (same : ∀ x h s, (go x h s).1 = child n x h) (st : σ) :
    (rule e ok n t go child st).1 = inferStep e ok n t child := by
  have fields (xs : List Expr) (h : ∀ x ∈ xs, sizeOf x < sizeOf t) (s : σ) :
      (batch xs (fun x hx => go x (h x hx)) s).1 =
        collect xs (fun x hx => child n x (h x hx)) :=
    batch_result _ _ _ (fun x hx => same x (h x hx)) _
  unfold inferStep
  cases t
  case' app f x => cases f
  all_goals simp only [rule,regular,siblings3,siblings,formation,binder,batch_pure,same]
  all_goals simp (disch := intro x hx; have := List.sizeOf_lt_of_mem hx; simp_wf; omega) only [fields]

/-- Exchanging independent premises preserves their conclusion, including
both usage modes and any emitted result. The final states may differ. -/
theorem siblings_exchange {σ A B C : Type} (left : σ → A × σ) (right : σ → B × σ)
    (finish : A → B → C) (hl : ∀ s t, (left s).1 = (left t).1)
    (hr : ∀ s t, (right s).1 = (right t).1) (st : σ) :
    (siblings left right finish st).1 = (siblings right left (flip finish) st).1 :=
  by unfold siblings flip; dsimp only; rw [hl st (right st).2, hr (left st).2 st]

/-! The check-only projection preserves the entire kernel result,
including the inferred type and the lazy bill for both liveness modes. -/
theorem forgetAttach {emit : Bool} (x : Walk D S t) (f) : (attach (emit := emit) x f).forget = x := by cases emit <;> cases x <;> rfl

theorem gather_eq {xs : List Expr} (f : ∀ x ∈ xs, Checked emit D S x) :
    gather (Each.build xs fun x h => (f x h).forget) = (collect xs f).forget := by
  induction xs with
  | nil => rfl
  | cons x xs ind =>
    simp only [Each.build, collect_cons]
    unfold combine
    cases f x (List.mem_cons_self ..) with
    | no => rfl
    | yes =>
      rw [Checked.forget,gather.eq_def]
      dsimp only; rw [ind (fun y h => f y (List.mem_cons_of_mem x h))]
      cases collect xs (fun y h => f y (List.mem_cons_of_mem x h)) <;> rfl

theorem forgetYes (v : View emit D S t) : (Checked.yes v).forget = Checked.yes (emit := false) v.good := rfl
theorem forgetNo (p : ¬ Yuta.Admission.Fine D S t) : (Checked.no (emit := emit) p).forget = Checked.no (emit := false) p := rfl

private theorem collect_eq {xs : List Expr}
    {f : ∀ x ∈ xs, Checked emit D S x} {g : ∀ x ∈ xs, Checked false D S x}
    (ih : ∀ x h, (f x h).forget = (g x h).forget) :
    (collect xs f).forget = (collect xs g).forget := by
  rw [← gather_eq,← gather_eq]
  congr 2
  funext x h
  exact ih x h

private def plainView (w : Good D S t) : View false D S t := w
private theorem down_good (w : Good D S t) : View.good (plainView w) = w := rfl

private def lower : Checked emit D S t → Checked false D S t
  | .no bad => .no bad
  | .yes v => .yes (plainView v.good)
private def lowerBatch {xs} : Batch emit D S xs → Batch false D S xs
  | .no bad => .no bad
  | .yes ws _ => .yes ws PUnit.unit

private theorem lower_eq {a : Checked emit D S t} {b : Checked false D S t}
    (h : a.forget = b.forget) : b = lower a := by
  cases a <;> cases b <;> simp only [forgetYes,forgetNo,Checked.yes.injEq,reduceCtorEq] at h
  · rfl
  · rw [lower,h]; rfl

private theorem lower_list {xs} {a : Batch emit D S xs} {b : Batch false D S xs}
    (h : a.forget = b.forget) : b = lowerBatch a := by
  cases a <;> cases b <;> simp only [Batch.forget,Goods.yes.injEq,reduceCtorEq] at h
  · rfl
  · rw [lowerBatch,h]; rfl

private theorem forgetLower (a : Checked emit D S t) : (lower a).forget = a.forget := by
  cases a <;> rfl

private theorem applyWith_map [cv : Conversion] {R T : Type} {d : Sig} {g : Ctx} (ok : Ready d) (w : Formed d g)
    {f x} (fn : Answer d g f) (arg : Answer d g x)
    (no : (¬ Has d g (.app f x)) → R)
    (yes : ∀ {k b A} (B : Expr), Types d g f (.pi k b A B) →
      Origin d g (.app f x) (Yuta.Term.subst [x] B) → TypeOf d g (Yuta.Term.subst [x] B) → R)
    (p : R → T) :
    p (applyWith ok w fn arg no yes) =
      applyWith ok w fn arg (fun h => p (no h)) (fun B j h u => p (yes B j h u)) := by
  have natural (bad : (¬ Has d g f) → R) (good : ∀ a, Types d g f a → TypeOf d g a → Compute.settled a = true → R) :
      p (fn.withHead ok w bad good) =
      fn.withHead ok w (fun h => p (bad h)) (fun a j u n => p (good a j u n)) := by cases fn <;> rfl
  unfold applyWith
  rw [natural]
  congr 1
  funext a j u n
  cases a <;> try rfl
  dsimp only
  split <;> rfl

private theorem forgetApp [cv : Conversion] {emit : Bool} (ok : Ready D.sig) (n : Known D S) {f x}
    (no : IsLambda f = false) (a : Checked emit D S f) (b : Checked emit D S x) :
    (applyW ok n no a b).forget = (applyW ok n no (lower a) (lower b)).forget := by
  cases a <;> cases b <;> try rfl
  simp only [applyW,lower,down_good]
  erw [applyWith_map (p := Checked.forget (emit := emit)),applyWith_map (p := Checked.forget (emit := false))]
  simp only [forgetAttach] <;> rfl

set_option maxHeartbeats 4000000 in
theorem project_eq [cv : Conversion] (e : Bool) (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :
    (project e ok n t).forget = (project false ok n t).forget := by
  refine project.induct (e := e) ok
    (fun m x a => a.forget = (project false ok m x).forget) ?_ n t
  intro S n t rec_ ih
  have child := fun {T} (l : Known D T) x h => lower_eq (ih l x h)
  have fields := fun (xs : List Expr) (h : ∀ x ∈ xs, sizeOf x < sizeOf t) =>
    lower_list (collect_eq (f := fun x hx => rec_ n x (h x hx))
      (g := fun x _ => project false ok n x) fun x hx => ih n x (h x hx))
  unfold inferStep
  rw [project_step]
  cases t
  case' app => rename_i f x; cases f
  all_goals simp only [rule,regular,siblings3,siblings,formation,binder,domain,batch_pure]
  all_goals try simp (disch := simp_wf; omega) only [forgetAttach,child,forgetLower]
  all_goals try simp (disch := intro x hx; have := List.sizeOf_lt_of_mem hx; simp_wf; omega) only [fields]
  all_goals try exact forgetApp _ _ _ _ _
  case fam => congr 1; cases collect _ _ <;> rfl
  all_goals clear child fields ih
  all_goals
    repeat' first
      | rfl
      | exact (forgetAttach _ _).trans (forgetAttach _ _).symm
      | (split <;> try simp_all only [lower,lowerBatch,reduceCtorEq,down_good])
  unfold packW
  dsimp only
  erw [packAt_map (f := Checked.forget (emit := e)),packAt_map (f := Checked.forget (emit := false))]
  simp only [forgetAttach] <;> rfl

def walkBoth (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :=
  project true ok n t

end WalkWith

def walk (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) : Walk D S t :=
  WalkWith.project false ok n t

namespace WalkWith

theorem forgetWalk (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    (walkBoth ok n t).forget = Yuta.Admission.walk ok n t := by
  rw [walkBoth,project_eq,Yuta.Admission.walk]; cases project false ok n t <;> rfl

/-- One walk returns the sparse bill and the original delayed machine output.
Neither a failed bill nor projection to usage forces the code. -/
@[inline] def Checked.withCode {t} (w : Checked true D S t) (live : Bool) :
    Option (Sparse × Thunk (Surface.Machine.Direct.Output D.sig S t)) :=
  match w with
  | .no _ => none
  | .yes v => ((v.good.withResult (Visit.code v)).use live).run

-- Attaching code neither consults the budget nor recomputes the child.
theorem withCode_attach (g : Good D S t) (make) (live : Bool) :
    (attach (emit := true) (.yes g) make).withCode live =
      (g.use live).run.map (fun s => (s,Thunk.mk fun _ => make rfl g.has)) :=
  Good.withResult_run g _ live

theorem walkBoth_usage (ok : Ready D.sig) (n : Known D S) (t : Expr) (live : Bool) :
    ((walkBoth ok n t).withCode live).map Prod.fst =
      (match Yuta.Admission.walk ok n t with
       | .no _ => none
       | .yes g => (g.use live).run) := by
  rw [← forgetWalk]
  cases walkBoth ok n t with
  | no => rfl
  | yes v => exact Good.withResult_fst _ _ _

end WalkWith

namespace DAG
open Yuta.Term.Shared
variable (ok : Ready D.sig) (n : Known D S)
abbrev WalkStore := Yuta.Term.Shared.Table (β := Walk D S) (walk ok n)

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
    change Good D S t at g
    have h : (fun | false => (Thunk.mk fun _ => g.use false).get
                  | true => (Thunk.mk fun _ => g.use true).get : (b : Bool) → Paid (Admit D S b t)) = g.use := by
      funext b; cases b <;> rfl
    unfold reuse
    simp only [h] <;> rfl

open WalkWith

-- A cache hit is evidence of the exact result, including both usage modes.
def cached (ok : Ready D.sig) {S : Scope} (n : Known D S) (t : Expr) :
    StateM (WalkStore ok n) (Result (walk ok n t)) :=
  descend (M := Known D) (A := fun m x => StateM (WalkStore ok m) (Result (walk ok m x))) (fun n t rec_ =>
   memo (f := walk ok n) t 0 t exprEq fun st =>
    let same := fun x (h : sizeOf x < sizeOf t) (s : WalkStore ok n) =>
      let r := rec_ n x h s
      (r.1.val,r.2)
    let fresh := fun {R : Scope} (m : Known D R) x (h : sizeOf x < sizeOf t) =>
      (value (rec_ m x h)).val
    let r := rule false ok n t same fresh st
    (⟨reuse r.1,by
      have hf : @fresh = fun {R} (m : Known D R) x _ => project false ok m x := by
        funext R m x h
        exact (value (rec_ m x h)).property
      unfold r
      rw [reuse_eq,hf]
      exact (rule_result false ok n t same _ (fun x h s => (rec_ n x h s).1.property) st).trans
        (project_step false ok n t).symm⟩,r.2)) n t

end DAG

def sharedWalk (ok : Ready D.sig) (n : Known D S) (t : Expr) : Walk D S t :=
  if Yuta.Term.Shared.large t then (Yuta.Term.Shared.value (DAG.cached ok n t)).val else walk ok n t

theorem sharedWalk_eq (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    sharedWalk ok n t = walk ok n t := by
  unfold sharedWalk
  split
  · exact (Yuta.Term.Shared.value (DAG.cached ok n t)).property
  · rfl

#print axioms sharedWalk_eq
#print axioms WalkWith.project_eq

/-! ## Entries and terms -/

/-- A failed walk rules out precisely those queries whose premises imply
Fine. The type test may inspect only the inferred answer, and the usage
test receives an unforced demand. Either can instead use a known proof. -/
@[inline] def Walk.request {t} (w : Walk D S t) {T U : Prop}
    (required : T → U → Fine D S t)
    (ty : ∀ {out}, out = S.at_ t → Answer D.sig S.ctx out → Decidable T)
    (usage : ((live : Bool) → Paid (Admit D S live t)) → Decidable U) :
    Decidable (T ∧ U) :=
  match w with
  | .no bad => .isFalse fun h => bad (required h.1 h.2)
  | .yes g => both (ty g.eq g.ans) fun _ => usage g.use

/-- The expected type must itself be a type. The argument is already
placed by the walk, even when the original expression was a redex. -/
@[inline] def Walk.check {t a} (w : Walk D S t) (ok : Ready D.sig) (n : Known D S)
    (ty : TypeOf D.sig S.ctx a) {U : Prop} (used : U → ∃ live u, Admit D S live t u)
    (usage : ((live : Bool) → Paid (Admit D S live t)) → Decidable U) :
    Decidable (Types D.sig S.ctx (S.at_ t) a ∧ U) :=
  w.request (fun j h => ⟨⟨_,j⟩,used h⟩) (fun e ans =>
    match against ok n.formed ty ans with
    | .isTrue j => .isTrue (e ▸ j)
    | .isFalse bad => .isFalse fun j => bad (e ▸ j)) usage

/-- A usage derivation permits checking only conversion, without
evaluating the demand again. -/
@[inline] def Walk.typeGiven {t a live u} (w : Walk D S t) (ok : Ready D.sig)
    (n : Known D S) (ty : TypeOf D.sig S.ctx a) (ad : Admit D S live t u) :
    Decidable (Judgment D S t (fun ty _ => ty a)) :=
  @decidable_of_iff _ _ (and_iff_left ad) (w.check ok n ty
    (fun h => ⟨live,u,h⟩) (fun _ => .isTrue ad))

/-- A type witness permits checking only the sparse usage condition. -/
@[inline] def Walk.useGiven {t} (w : Walk D S t) (typed : Has D.sig S.ctx (S.at_ t))
    (live : Bool) {P : Uses → Prop} (p : ∀ s : Sparse, Decidable (P s.den)) :
    Decidable (Judgment D S t (fun _ use => ∃ u, use live u ∧ P u)) :=
  @decidable_of_iff _ _ (and_iff_right typed) (w.request
    (fun h ⟨u,ad,_⟩ => ⟨h,live,u,ad⟩) (fun _ _ => .isTrue typed)
    (fun use => satisfies (use live) p))

/-- The same annotation rule for declarations, expected types and type
formation. Only the first two need to retain the placed expression. -/
@[inline] def Walk.annotation {a} (w : Walk D S a) (ok : Ready D.sig) (n : Known D S)
    {R : Type} (no : (¬ (TypeOf D.sig S.ctx (S.at_ a) ∧ ∃ u, Admit D S false a u)) → R)
    (yes : ∀ g : Good D S a, TypeOf D.sig S.ctx g.out → (∃ u, Admit D S false a u) → R) : R :=
  match w.sorted ok n.formed with
  | .no bad => no fun ⟨⟨l,j⟩,u,h⟩ => bad ⟨⟨l,j⟩,⟨_,j⟩,_,u,h⟩
  | .yes g _ l j =>
    match existsR (g.use false) with
    | .isFalse bad => no fun h => bad h.2
    | .isTrue sh => yes g ⟨l,j⟩ sh

def typeR (ok : Ready D.sig) (n : Known D S) (a : Expr) : Decidable (TypeOf D.sig S.ctx (S.at_ a) ∧ ∃ u, Admit D S false a u) :=
  (sharedWalk ok n a).annotation ok n .isFalse fun g ty sh => .isTrue ⟨g.eq ▸ ty,sh⟩

def reusableR (r : Ctx) (s : Sparse) : Decidable (Reusable r s.den) := eachR r s (P := fun m d => m.weight.get 0 = .many ∧ Fits m d) fun _ _ => inferInstance

/-- Enumerate the finite view once. The equivalence proof is erased. -/
instance budgetR (r : Ctx) (u : Uses) : Decidable (Budget r u) :=
  @decidable_of_iff _ _ Budget.iff_fin.symm (Yuta.Decision.Total.budgetR r u)

/-- A checked conclusion. The default payload retains the delayed builder.
Changing the payload does not change the typing or resource judgments.
Use Issued.project to certify the origin of a particular payload. -/
structure Issued (D : Fams) (S : Scope) (t : Expr)
    (α : Type := Thunk (Surface.Machine.Direct.Output D.sig S t))
    (live : Bool := true) (P : Uses → Prop := Budget S.frame) where
  ty : Expr
  cost : Sparse
  emit : α
  derivation : Judgment D S t (fun typed use => typed ty ∧ use live cost.den)
  formed : TypeOf D.sig S.ctx ty
  budget : P cost.den

namespace Issued
variable {t : Expr} {α β γ : Type}

theorem typed {live P} (q : Issued D S t α live P) : Types D.sig S.ctx (S.at_ t) q.ty :=
  q.derivation.1

theorem admit {live P} (q : Issued D S t α live P) : Admit D S live t q.cost.den :=
  q.derivation.2

@[inline] def output {live P} (q : Issued D S t (live := live) (P := P)) := q.emit.get

/-- The consumer can use the whole checked conclusion, including erased proofs. -/
@[inline] def map (q : Issued D S t α) (f : Issued D S t α → β) : Issued D S t β :=
  ⟨q.ty,q.cost,f q,q.derivation,q.formed,q.budget⟩

theorem map_id (q : Issued D S t α) : q.map (·.emit) = q := rfl

theorem map_map (q : Issued D S t α) (f : Issued D S t α → β)
    (g : Issued D S t β → γ) :
    (q.map f).map g = q.map (fun x => g (x.map f)) := rfl

/-- The source is existential in Prop. The runtime need not retain it. -/
abbrev Projected (f : Issued D S t α → β) :=
  {p : Issued D S t β // ∃ q : Issued D S t α, p = q.map f}

@[inline] def project (q : Issued D S t α) (f : Issued D S t α → β) : Projected f :=
  ⟨q.map f,q,rfl⟩

end Issued

variable {t : Expr} in
/-- A premise pays its own usage. Only the caller knows whether it must
also exhaust the frame. Both the evidence and the predicate erase. -/
@[inline] def Good.issueWith {α β : Type} (v : Good D S t (A := β)) (live : Bool) (P : Uses → Prop)
    (pay : ∀ s : Sparse, Decidable (P s.den)) (fail : α)
    (finish : Issued D S t β live P → α) : α :=
  (v.use live).withWitness P pay (fun _ => fail) fun s ad cap =>
    finish ⟨v.ty,s,v.payload,⟨v.eq ▸ v.typed,ad⟩,v.formed,cap⟩

namespace WalkWith
variable {t : Expr}

def Visit.issue (v : Visit D S t) : Option (Issued D S t) :=
  v.issueWith true (Budget S.frame) (fun s => budgetR S.frame s.den) none some

theorem Visit.issueWith_eq {α : Type} (v : Visit D S t)
    (pay : ∀ s : Sparse, Decidable (Budget S.frame s.den))
    (fail : α) (finish : Issued D S t → α) :
    v.issueWith true (Budget S.frame) pay fail finish = v.issue.elim fail finish := by
  rw [show pay = (fun s : Sparse => budgetR S.frame s.den) from Subsingleton.elim _ _]
  unfold Visit.issue Good.issueWith Yuta.Decision.Total.Via.withWitness
  split <;> first | rfl | split <;> rfl

/-- Decide the demand of the already checked rule. Project before
returning, so the caller need not allocate an intermediate record. -/
@[inline] def Checked.resolve {emit : Bool} {α : Type} (w : Checked emit D S t)
    (live : Bool) (P : Uses → Prop) (pay : ∀ s : Sparse, Decidable (P s.den))
    (failure : String) (finish : Issued D S t (Payload emit D S t) live P → α) : E α :=
  match w with
  | .no _ => .error "the kernel refuses it"
  | .yes v => Good.issueWith v live P pay (.error failure) (fun q => .ok (finish q))

theorem Checked.resolve_map {emit : Bool} {α : Type} (w : Checked emit D S t)
    (live : Bool) (P : Uses → Prop) (pay pay' : ∀ s : Sparse, Decidable (P s.den))
    (failure : String) (finish : Issued D S t (Payload emit D S t) live P → α) :
    w.resolve live P pay failure finish = (w.resolve live P pay' failure id).map finish := by
  rw [show pay = pay' from Subsingleton.elim _ _]
  cases w with
  | no => rfl
  | yes v =>
    simp only [Checked.resolve,Good.issueWith,Yuta.Decision.Total.Via.withWitness]
    split <;> first | rfl | split <;> rfl

/-- Forgetting generation preserves the exact sparse representation, including
the refusal path. No extensional quotient or evaluation of the payload. -/
theorem Checked.resolve_forget {emit : Bool} (w : Checked emit D S t)
    (live : Bool) (P : Uses → Prop) (pay : ∀ s : Sparse, Decidable (P s.den))
    (failure : String) {α : Type} (finish : Expr → Sparse → α) :
    w.resolve live P pay failure (fun q => finish q.ty q.cost) =
      w.forget.resolve live P pay failure (fun q => finish q.ty q.cost) := by
  cases emit <;> cases w <;> rfl

/-- The inferred type is unique up to conversion. Usage is exact. -/
theorem Checked.resolve_iff {emit : Bool} (w : Checked emit D S t) (live : Bool) (P : Uses → Prop)
    (pay : ∀ s : Sparse, Decidable (P s.den)) (failure : String) (a : Expr) (u : Uses) :
    (∃ q, w.resolve live P pay failure id = .ok q ∧ Join q.ty a ∧ q.cost.den = u) ↔
    Judgment D S t (fun ty use => ty a ∧ use live u ∧ P u) := by
  constructor
  · rintro ⟨q,_,j,rfl⟩
    exact ⟨.conv q.typed j,q.admit,q.budget⟩
  · rintro ⟨ty,use,cap⟩
    have joint := (w.forget.joint_iff a live u).mpr ⟨ty,use⟩
    cases w with
    | no _ => exact False.elim joint
    | yes v =>
      simp only [Checked.resolve]
      obtain ⟨j,ad⟩ : Join v.ty a ∧ (v.use live).run.map Sparse.den = some u := by
        cases emit <;> exact joint
      unfold Good.issueWith Yuta.Decision.Total.Via.withWitness
      split
      · rename_i h; rw [h] at ad; contradiction
      · rename_i s h; rw [h] at ad; cases ad
        split
        · exact ⟨_,rfl,j,rfl⟩
        · contradiction

/-- The graph of any execution of the rule (including cached children).
The inferred representative may have been normalized. Its origin retains
the full premises of the last syntax rule, with conversion inside children. -/
theorem Checked.resolve_origin_iff {emit : Bool} (w : Checked emit D S t)
    (live : Bool) (P : Uses → Prop) (pay : ∀ s : Sparse, Decidable (P s.den))
    (failure : String) (a : Expr) (u : Uses) :
    (∃ q, w.resolve live P pay failure id = .ok q ∧ Join q.ty a ∧ q.cost.den = u) ↔
      (∃ b, Origin D.sig S.ctx (S.at_ t) b ∧ Join b a) ∧ Admit D S live t u ∧ P u :=
  (w.resolve_iff live P pay failure a u).trans (and_congr types_iff_origin Iff.rfl)

open Surface.Machine in
/-- One successful judgment fixes the output for every slot mask and
target at once. Generation is a conclusion, never an input premise. -/
theorem Checked.projects (w : Checked true D S t) (live : Bool) (P : Uses → Prop)
    (pay : ∀ s : Sparse, Decidable (P s.den)) (failure : String) (a : Expr) (u : Uses) :
    (∃ q, w.resolve live P pay failure id = .ok q ∧ Join q.ty a ∧ q.cost.den = u ∧
      ∀ (l : List Bool) {z : Native.Target} (o : Native.Ops z.Out) (f : z.Out),
        Generates o D.sig S l t f ↔ q.output.build l .same o = f) ↔
    Judgment D S t (fun ty use => ty a ∧ use live u ∧ P u) := by
  rw [← w.resolve_iff live P pay failure a u]
  constructor
  · exact fun ⟨q,h,j,e,_⟩ => ⟨q,h,j,e⟩
  · rintro ⟨q,h,j,e⟩
    obtain ⟨out,graph⟩ := q.admit.generation
    exact ⟨q,h,j,e,by rw [q.output.build_unique out]; exact graph⟩

/-- Exact graph of one checked rule, in any context and for either demand.
The expected type is compared by conversion, never by syntax. No budget or
generation assumption is needed on a rejected premise. -/
theorem Checked.realizes (w : Checked true D S t) (live : Bool) (P : Uses → Prop)
    (pay : ∀ s : Sparse, Decidable (P s.den)) (failure : String) (a : Expr) (u : Uses)
    (l : List Bool) {z : Surface.Machine.Native.Target}
    (o : Surface.Machine.Native.Ops z.Out) (f : z.Out) :
    (∃ q : Issued D S t (live := live) (P := P),
      w.resolve live P pay failure id = .ok q ∧
      Join q.ty a ∧ q.cost.den = u ∧ q.output.build l .same o = f) ↔
    Types D.sig S.ctx (S.at_ t) a ∧ Admit D S live t u ∧ P u ∧
      Surface.Machine.Generates o D.sig S l t f := by
  constructor
  · rintro ⟨q,_,j,rfl,rfl⟩
    exact ⟨.conv q.typed j,q.admit,q.budget,q.output.generated l o⟩
  · rintro ⟨ty,ad,cap,gen⟩
    obtain ⟨q,hit,j,eq,all⟩ := (w.projects live P pay failure a u).mpr ⟨ty,ad,cap⟩
    exact ⟨q,hit,j,eq,(all l o f).mp gen⟩

theorem Visit.issue_iff (v : Visit D S t) :
    v.issue.isSome = true ↔ ∃ u, Admit D S true t u ∧ Budget S.frame u := by
  constructor
  · intro h
    exact ⟨_,(v.issue.get h).admit,(v.issue.get h).budget⟩
  · rintro ⟨u,a,b⟩
    rw [← (v.use true).iff_run] at a
    unfold Visit.issue Good.issueWith Yuta.Decision.Total.Via.withWitness
    split
    · rename_i e; rw [e] at a; cases a
    · rename_i s e; rw [e] at a; cases a
      split
      · rfl
      · contradiction

end WalkWith

/-- A term against a type that is known to be one. -/
def bodyR (ok : Ready D.sig) (n : Known D S) {a : Expr} (ty : TypeOf D.sig S.ctx a) (live : Bool) (t : Expr) {P : Uses → Prop}
    (p : (s : Sparse) → Decidable (P s.den))
    (result : Unit → Walk D S t := fun _ => sharedWalk ok n t) : Decidable (Types D.sig S.ctx (S.at_ t) a ∧ ∃ u, Admit D S live t u ∧ P u) :=
  let w := result ()
  @decidable_of_iff _ _ (by
    apply Iff.intro
    · rintro ⟨u,h,p⟩
      obtain ⟨j,ad⟩ := (w.joint_iff a live u).mp h
      exact ⟨j,u,ad,p⟩
    · rintro ⟨j,u,ad,p⟩
      exact ⟨u,(w.joint_iff a live u).mpr ⟨j,ad⟩,p⟩)
    ((w.demand ok n ty live).satisfies p)

-- Cache the executable fragment and roots on first demand.
-- Explicit instruction projections are not cached.
structure EntryCode where
  cost : Sparse
  issued : Thunk (Surface.Machine.Native.Fragment × (Nat × Surface.Machine.Root) × List Surface.Machine.Root × List Surface.Machine.Relay × Bool)

-- Force the single cached output. Do not keep the emitter (with its
-- captured premises) alive after code generation.
@[inline] def EntryCode.fragment (c : EntryCode) := c.issued.get.1
def EntryCode.code (c : EntryCode) := c.fragment.code
def EntryCode.head (c : EntryCode) := c.issued.get.2.1
def EntryCode.exits (c : EntryCode) := c.issued.get.2.2.1
def EntryCode.relays (c : EntryCode) := c.issued.get.2.2.2.1
def EntryCode.freshElim (c : EntryCode) := c.issued.get.2.2.2.2
def EntryCode.returnRoot (c : EntryCode) :=
  if c.freshElim then Surface.Machine.Root.fresh else Surface.Machine.Direct.result c.head 0

def EntryCode.Valid (D : Fams) (S : Scope) (i : Item) (c : EntryCode) :=
  ∀ t, i.body = some t →
    Admit D S i.mode.consumes t c.cost.den ∧
    Surface.Machine.Emits D.sig S (S.names.map (·.live)) t c.code ∧
    (∀ n, Surface.Machine.Direct.result c.head n = Surface.Machine.Root.after n t) ∧
    c.exits = Surface.Machine.Root.exits t ∧
    c.relays = Surface.Machine.Relay.table t ∧
    (c.freshElim = true ↔ Surface.Machine.FreshElim t)

abbrev Saved (D : Fams) (S : Scope) (i : Item) :=
  {c : EntryCode // EntryCode.Valid D S i c}

def noBody (i : Item) (e : i.body = none) : Saved D S i :=
  ⟨⟨.none,.pure (.absent,(0,.unknown),[],[],false)⟩,fun _ h => by rw [e] at h; contradiction⟩

/-- Local bindings and declarations cache the same projection. -/
def EntryCode.cache {sig σ t} (live : List Bool) (cost : Sparse)
    (out : Thunk (Surface.Machine.Direct.Output sig σ t)) : EntryCode :=
  ⟨cost,.mk fun _ =>
    let o := out.get
    (o.emit live,o.head,o.exits,o.relays,o.freshElim)⟩

def saveBody {i : Item} {t : Expr} (e : i.body = some t)
    (out : Thunk (WalkWith.Written D S t)) (s : Sparse) (a : Admit D S i.mode.consumes t s.den) :
    Saved D S i :=
  ⟨EntryCode.cache (S.names.map (·.live)) s out,
    fun x h => by
      cases Option.some.inj (e.symm.trans h)
      exact ⟨a,out.get.emits _,out.get.applied_eq,out.get.exits_eq,out.get.relays_eq,out.get.freshElim_iff⟩⟩

-- Only an entry installed into a module requests the emitting projection.
private def entryWalk (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    (emit : Bool) → WalkWith.Checked emit D S t
  | true => WalkWith.walkBoth ok n t
  | false => sharedWalk ok n t

/-- What a check of an entry leaves: the scope with the entry, computed once. -/
inductive Step (emit : Bool) (D : Fams) (S : Scope) (i : Item) where
  | yes (ok : ItemOK D S i) (T : Scope) (eq : T = S.add i) (known : Known D T) (saved : emit = true → Saved D S i)
  | no (bad : ¬ ItemOK D S i)

def step (ok : Ready D.sig) (n : Known D S) (i : Item) (emit := true) : Step emit D S i :=
  (sharedWalk ok n i.ty).annotation ok n
    (fun bad => .no fun h => bad ⟨h.type,h.shown⟩) fun a ty sh =>
    have T : TypeOf D.sig S.ctx (S.at_ i.ty) := a.eq ▸ ty
    match e : i.body with
    | none => .yes ⟨T,sh,fun t h => by rw [e] at h; cases h⟩ (S.bind ⟨i.mode,a.out⟩) (by simp only [Scope.add,e,a.eq]) (n.bind ok _ ty) (fun _ => noBody i e)
    | some t => match entryWalk ok n t emit with
      | .no bad => .no fun h => by obtain ⟨j,_,u,a,_⟩ := h.body t e; exact bad ⟨⟨_,j⟩,_,u,a⟩
      | .yes v =>
        let x := v.good
        match against ok n.formed (a := a.out) ty x.ans with
        | .isFalse bad => .no fun h => bad (x.eq ▸ a.eq ▸ (h.body t e).1)
        | .isTrue r => match givesAt ok n.formed i.mode x.eq ⟨_,x.typed⟩ with
          | .isFalse bad => .no fun h => bad (h.body t e).2.1
          | .isTrue g =>
            (x.use i.mode.consumes).withWitness (fun u => i.mode.consumes = true → Reusable S.frame u)
              (fun s => whenR fun _ => reusableR S.frame s)
              (fun bad => .no fun h => bad (h.body t e).2.2) fun s ad cap =>
                .yes ⟨T,sh,fun t' h => by
                  rw [e] at h; cases h; exact ⟨x.eq ▸ a.eq ▸ r,g,_,ad,cap⟩⟩
                  (S.put i.mode x.out) (by simp only [Scope.add,e,x.eq]) (n.put r ty)
                  (fun on_ => saveBody e (v.full on_).code s ad)

def itemR (ok : Ready D.sig) (n : Known D S) (i : Item) : Decidable (ItemOK D S i) := match step ok n i false with
  | .yes h _ _ _ _ => .isTrue h
  | .no bad => .isFalse bad

inductive Stored (D : Fams) : List Item → List EntryCode → Prop where
  | nil : Stored D [] []
  | cons : Stored D is cs → EntryCode.Valid D (scope is) i c → Stored D (i::is) (c::cs)

/-- A module that was checked. -/
structure Module (D : Fams) where
  items : List Item
  scope : Scope
  eq : scope = Yuta.Admission.scope items
  built : Built D items
  known : Known D scope
  entries : List EntryCode
  stored : Stored D items entries

def Module.empty : Module D := ⟨[],{},rfl,.nil,.empty,[],.nil⟩

/-- The scope with one more entry that is known to be accepted, computed once. -/
structure Grown (D : Fams) (S : Scope) (i : Item) where
  scope : Scope
  eq : scope = S.add i
  known : Known D scope

/-- Store the declaration, its scope and its saved execution information
together, whether supplied by the checker or a transported derivation. -/
@[inline] def Module.extend (m : Module D) (i : Item) (h : ItemOK D m.scope i)
    (g : Grown D m.scope i) (c : Saved D m.scope i) : Module D :=
  ⟨i::m.items,g.scope,by rw [g.eq,m.eq]; rfl,.cons m.built (m.eq ▸ h),g.known,
    c.val::m.entries,.cons m.stored (by rw [← m.eq]; exact c.property)⟩

def Module.push (ok : Ready D.sig) (m : Module D) (i : Item) : Option (Module D) := match step ok m.known i with
  | .yes h T e k save => some (m.extend i h ⟨T,e,k⟩ (save rfl))
  | .no _ => none

/-- The checker accepts an entry exactly when the rules do. -/
theorem push_iff (ok : Ready D.sig) (m : Module D) (i : Item) : (m.push ok i).isSome = true ↔ ItemOK D (Yuta.Admission.scope m.items) i := by
  rw [← m.eq]
  unfold Module.push; split <;> simp_all

/-- The existing proposition decided by termR, including the annotation. -/
abbrev CheckedTerm (D : Fams) (S : Scope) (t a : Expr) :=
  TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Admit D S false a u) ∧ ∃ u, TermOK D S t a u

/-- The checker accepts a term exactly when the rules do. -/
def termFrom (ok : Ready D.sig) (n : Known D S) (t a : Expr)
    (body : ∀ {A : Expr}, TypeOf D.sig S.ctx A →
      Decidable (Types D.sig S.ctx (S.at_ t) A ∧ ∃ u, Admit D S true t u ∧ Budget S.frame u)) :
    Decidable (CheckedTerm D S t a) :=
  (sharedWalk ok n a).annotation ok n
    (fun bad => .isFalse fun h => bad ⟨h.1,h.2.1⟩) fun A ty sh =>
    match body (A := A.out) ty with
    | .isTrue good => .isTrue ⟨A.eq ▸ ty,sh,good.2.elim fun u h => ⟨u,A.eq ▸ good.1,h.1,h.2⟩⟩
    | .isFalse bad => .isFalse fun h => by obtain ⟨u,j,k,b⟩ := h.2.2; exact bad ⟨A.eq ▸ j,u,k,b⟩

@[inline] def termWith (ok : Ready D.sig) (n : Known D S) (t a : Expr)
    (result : Unit → Walk D S t) : Decidable (CheckedTerm D S t a) :=
  termFrom ok n t a fun ty => bodyR ok n ty true t (fun s => budgetR S.frame s.den) result

def termR (ok : Ready D.sig) (n : Known D S) (t a : Expr) : Decidable (CheckedTerm D S t a) :=
  termWith ok n t a fun _ => sharedWalk ok n t

/-- Retain the substitution already computed by the walk. A rejected
annotation never forces the body. -/
def checkedOutput (ok : Ready D.sig) (n : Known D S) (t a : Expr) : Option Expr :=
  let w := Thunk.mk fun _ => sharedWalk ok n t
  match termWith ok n t a (fun _ => w.get) with
  | .isFalse _ => none
  | .isTrue _ => match w.get with
    | .yes g => some g.out
    | .no _ => none

theorem checkedOutput_iff (ok : Ready D.sig) (n : Known D S) (t a : Expr) {x} :
    checkedOutput ok n t a = some x ↔ CheckedTerm D S t a ∧ S.at_ t = x := by
  unfold checkedOutput
  dsimp only
  split
  · rename_i bad _; exact iff_of_false nofun (fun h => bad h.1)
  · rename_i j _
    split
    · rename_i g _; simp only [g.eq,Option.some.injEq,and_iff_right j]
    · rename_i bad _
      obtain ⟨u,h⟩ := j.2.2
      exact (bad ⟨⟨_,h.typed⟩,true,u,h.admit⟩).elim

#print axioms walk
#print axioms push_iff
#print axioms termR
end Yuta.Admission
