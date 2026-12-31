import SplitUse

/-! A two-component interpretation of OneContext.Pays. Build after SplitUse
in the same reference environment. The selector is in the destination
context and must be shared across summands. It is not a source support.
No assertion that a single component by itself is a typing substitution. -/
namespace SplitPays
open UK2 UK3 OneContext Param SplitUse
open ReadSub (Mask)

abbrev Route := Mask → Uses → Pair
variable {D : Fams} {S : Scope} {t : Expr} {F : Placement}

-- A specification, also the implementation for an opaque base placement.
def lift (F : Placement) : Route := fun m u => cut m (F u)
def select (m : Mask) (F : Placement) : Placement := fun u i => if m i then F u i else 0

theorem linear (h : Linear F) (m : Mask) : Linear (select m F) where
  empty := by funext i; simp [select,h.empty,UK3.zero]
  add := by
    intro u v
    funext i
    simp only [select,h.add,plus]
    cases m i <;> rfl
  scale := by
    intro a u
    funext i
    simp only [select,h.scale,times]
    cases m i
    · exact (timesNone a).symm
    · rfl
  arms := by
    intro J ms b k fair i c
    simp only [select]
    cases m i
    · exact Fair.zero
    · exact h.arms fair i c

-- Including the kernel's nontrivial constraint on recursive branches.
theorem both_linear (p : OneContext.Pays D S F) (m : Mask) :
    Linear (fun u => (lift F m u).1) ∧ Linear (fun u => (lift F m u).2) := by
  refine ⟨linear p.linear m,?_⟩
  have eq : (fun u => (lift F m u).2) = select (fun i => !m i) F := by
    funext u i; cases e : m i <;> simp [lift,cut,select,e]
  rw [eq]
  exact linear p.linear _

theorem branches (p : OneContext.Pays D S F) (m : Mask) {bs u} (h : UK3.Bill bs u) :
    UK3.Bill (through (fun v => (lift F m v).1) bs) (lift F m u).1 ∧
    UK3.Bill (through (fun v => (lift F m v).2) bs) (lift F m u).2 :=
  ⟨(both_linear p m).1.bill h,(both_linear p m).2.bill h⟩

def add (x y : Pair) : Pair := (plus x.1 y.1,plus x.2 y.2)
def weight (a : YutaUsage.D) (x : Pair) : Pair := (times a x.1,times a x.2)

theorem plus_eq (p : OneContext.Pays D S F) (m : Mask) (u v : Uses) :
    lift F m (plus u v) = add (lift F m u) (lift F m v) :=
  Prod.ext ((both_linear p m).1.add ..) ((both_linear p m).2.add ..)

theorem times_eq (p : OneContext.Pays D S F) (m : Mask) (a : YutaUsage.D) (u : Uses) :
    lift F m (times a u) = weight a (lift F m u) :=
  Prod.ext ((both_linear p m).1.scale ..) ((both_linear p m).2.scale ..)

-- Interpret context operations directly. No final scan or reconstruction
-- of the combined use vector. In put, split the image, not the source name.
def base : Route := fun m u => cut m u

def bind (r : Route) : Route := fun m u =>
  let q := r (fun i => m (i+1)) (tail u)
  (push (if m 0 then u 0 else 0) q.1, push (if m 0 then 0 else u 0) q.2)

def put (r : Route) (w : Uses) : Route := fun m u =>
  add (weight (u 0) (cut m w)) (r m (tail u))

theorem bind_eq (F : Placement) : bind (lift F) = lift (extend F) := by
  funext m u
  apply Prod.ext <;> funext i <;> cases i <;> rfl

theorem put_eq (F : Placement) (w : Uses) :
    put (lift F) w = lift (Usage.replaceTop w ∘ extend F) := by
  funext m u
  apply Prod.ext <;> funext i <;>
    simp only [put,lift,add,weight,cut,Function.comp_apply,Usage.replaceTop,
      extend,tail,push,plus,times] <;>
    cases e : m i <;> simp [timesNone,YutaUsage.Rig.za] <;> rfl

-- A proposition, not a second judgement or an executable graph.
def Represents (D : Fams) (S : Scope) (F : Placement) (r : Route) : Prop :=
  OneContext.Pays D S F ∧ r = lift F

variable {r : Route}

theorem canonical (p : OneContext.Pays D S F) : Represents D S F (lift F) := ⟨p,rfl⟩

theorem Represents.bind (p : Represents D S F r) (ok : Ready D.sig) (b : Binder) :
    Represents D (S.bind b) (extend F) (SplitPays.bind r) :=
  ⟨p.1.bind ok b,by rw [p.2,bind_eq]⟩

theorem Represents.put (p : Represents D S F r) (ok : Ready D.sig) {b : Binder}
    {x w} (ty : Types D.sig S.ctx x b.ty)
    (paid : b.mode.consumes = true → Spends (flat D.sig) S.ctx x w)
    (hi : Usage.Upper (Param.frame D.sig S.ctx) (times b.mode.weight w)) :
    Represents D (S.put b.mode x) (Usage.replaceTop w ∘ extend F) (SplitPays.put r w) :=
  ⟨p.1.put ok ty paid hi,by rw [p.2,put_eq]⟩

theorem Represents.total (p : Represents D S F r) (m : Mask) (u : Uses) :
    SplitUse.total (r m u) = F u := by rw [p.2]; exact restore ..

theorem Represents.separate (p : Represents D S F r) (m : Mask) (u : Uses) (i : Nat) :
    (r m u).1 i = 0 ∨ (r m u).2 i = 0 := by rw [p.2]; exact SplitUse.separate ..

-- A fixed destination choice forces the implementation, even if it
-- arrives via several layers of definitions and binders.
theorem unique_route (all : ∀ m u, total (r m u) = F u)
    (side : ∀ m u i, if m i then (r m u).2 i = 0 else (r m u).1 i = 0) :
    r = lift F := by
  funext m u
  exact SplitUse.unique (all m u) (side m u)

-- The ordinary Good.use projection is obtained from the base context.
abbrev Output := Route → Pair
def den (x : Output) := total (x base)
def emit (x : DualUse.Bill) : Output := fun r => r (ResultSub.supp x.2) x.1.den
theorem emit_den (x : DualUse.Bill) : den (emit x) = DualUse.den x := restore ..

def via {p : M1.Total.Rule Uses} (a : DualUse.Both p) : Via den p :=
  ⟨a.run.map emit,by
    intro u
    rw [Option.map_map,show den ∘ emit = DualUse.den from funext emit_den]
    exact a.iff_run u⟩

def derive (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) :
    Shared.Good D S t ⟨Output,den⟩ :=
  let g := DualUse.ofVisit v env
  ⟨g.out,g.eq,g.ty,g.typed,g.formed,fun live => via (g.use live)⟩

theorem projection (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) (live : Bool) :
    ((derive v env).use live).run.map den = (v.good.use live).run.map Sparse.den := by
  simp only [derive,via,Option.map_map]
  rw [show den ∘ emit = DualUse.den from funext emit_den]
  exact DualUse.sameBill _ _

theorem checked (tab : Tabled D) (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {a}
    (hit : ((derive v env).use true).run = some a)
    (p : Represents D S F r)
    (src : Usage.Upper S.frame (den a))
    (dst : Usage.Upper (Param.frame D.sig S.ctx) (F (den a))) :
    ∃ u z, Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ t) z u ∧ Within u (F (den a)) ∧
      Realizes (a r) (F (den a)) ((ReadSub.need z).ask true) := by
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  have old : ((SplitUse.derive v env).use true).run = some (SplitUse.distribute b) :=
    Option.map_eq_some_iff.mpr ⟨b,h,rfl⟩
  rw [p.2]
  exact SplitUse.checked tab v env old p.1 src dst

-- If each side chooses its own result support, combine with merge,
-- rather than adding components under incompatible selectors.
theorem fork (p : Represents D S F r) {u v : Uses} {m n : Mask}
    (left : UseSplit.Part (F u) m) (right : UseSplit.Part (F v) n) :
    merge (r m u) (r n v) = r (ReadSub.both m n) (plus u v) := by
  unfold merge
  rw [p.total,p.total,p.2]
  unfold lift
  rw [(exact_iff ..).mpr left,(exact_iff ..).mpr right,p.1.linear.add]

theorem swap (p : Represents D S F r) {u v : Uses} {m n : Mask}
    (left : UseSplit.Part (F u) m) (right : UseSplit.Part (F v) n) :
    r (ReadSub.both m n) (plus u v) = merge (r n v) (r m u) := by
  rw [← fork p left right,SplitUse.exchange]

-- Two child contexts share one slot. Naive addition under different
-- selectors leaves a live share on both sides. The joint choice keeps
-- both contributions, even when their sum is many.
theorem overlap :
    let a := base (fun _ => true) (delta 0)
    let b := base (fun _ => false) (delta 0)
    ResultSub.supp (add a b).1 0 = true ∧
    ResultSub.supp (add a b).2 0 = true ∧
    ((merge a b).1 0).get 1 = .many ∧ ((merge a b).2 0).get 1 = .none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A concrete answer to SplitUse.no_forward. No split on the original
-- name can do this. Splitting its image in put does it directly.
theorem twoInputs :
    let w := plus (delta 0) (delta 1)
    let m := ResultSub.supp (delta 0)
    let q := put base w m (delta 0)
    Realizes q (SplitUse.expand (delta 0)) m ∧
    ¬ ∃ p : Pair, total p = delta 0 ∧ ResultSub.supp (SplitUse.expand p.1) = m := by
  refine ⟨?_,SplitUse.no_forward⟩
  rw [show base = lift id from rfl,put_eq]
  exact SplitUse.after_expand

#print axioms both_linear
#print axioms branches
#print axioms Represents.put
#print axioms unique_route
#print axioms projection
#print axioms checked
#print axioms fork
#print axioms twoInputs
end SplitPays
