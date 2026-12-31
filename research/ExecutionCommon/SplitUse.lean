import DualUse

/-! Computing the witnesses of UseSplit.Part at the Good.use boundary.
The source names and the placed context need not have the same length.
Keep the placement parameter abstract until the client chooses a context.
First project by identity to recover Admit. For result correctness use
the actual OneContext.Pays witness, only on the live path. -/
namespace SplitUse
open UK2 UK3 OneContext Param Yuta.Memory
open ResultSub (supp)
open ReadSub (Mask need)

abbrev Pair := Uses × Uses
def total (p : Pair) := plus p.1 p.2
def cut (m : ReadSub.Mask) (u : Uses) : Pair :=
  (fun i => if m i then u i else 0, fun i => if m i then 0 else u i)

theorem restore (m : ReadSub.Mask) (u : Uses) : total (cut m u) = u := by
  funext i
  change (if m i then u i else 0) + (if m i then 0 else u i) = u i
  cases m i
  · exact YutaUsage.Rig.za _
  · exact OneContext.plusNone _

theorem separate (m : ReadSub.Mask) (u : Uses) (i : Nat) :
    (cut m u).1 i = 0 ∨ (cut m u).2 i = 0 := by
  cases e : m i <;> simp [cut,e]

-- The two witnesses are canonical if the entire grade at each position
-- follows one side (including its ghost component).
theorem unique {m : ReadSub.Mask} {u : Uses} {p : Pair} (all : total p = u)
    (side : ∀ i, if m i then p.2 i = 0 else p.1 i = 0) :
    p = cut m u := by
  subst u
  apply Prod.ext <;> funext i <;> specialize side i <;> cases e : m i <;>
    simp [e] at side <;> simp [cut,e,total,plus,side,OneContext.plusNone,YutaUsage.Rig.za]

theorem support (m : ReadSub.Mask) (u : Uses) :
    supp (cut m u).1 = m ↔ ∀ i, m i = true → supp u i = true := by
  constructor
  · intro h i e
    have a := congrFun h i
    simpa [supp,cut,e] using a
  · intro h
    funext i
    cases e : m i with
    | false => simp [supp,cut,e]; rfl
    | true => simpa [supp,cut,e] using h i e

theorem exact_iff (m : ReadSub.Mask) (u : Uses) :
    supp (cut m u).1 = m ↔ UseSplit.Part u m := by
  constructor
  · exact fun h => ⟨_,_,(restore m u).symm,h⟩
  · rintro ⟨k,r,rfl,rfl⟩
    apply (support ..).mpr
    intro i e
    simp [ResultSub.add,ReadSub.both,e]

theorem smaller {u v : Uses} (h : Within u v) (m : ReadSub.Mask) :
    Within (cut m u).1 (cut m v).1 ∧ Within (cut m u).2 (cut m v).2 := by
  constructor <;> intro i c <;> cases e : m i <;>
    simp only [cut,e,ite_true,Bool.false_eq_true,ite_false] <;>
    first | exact h i c | exact ⟨Nat.le_refl _,fun _ => trivial⟩

theorem liftPart {u v : Uses} {m : ReadSub.Mask} (h : Within u v)
    (part : UseSplit.Part u m) : supp (cut m v).1 = m := by
  apply (support ..).mpr
  intro i e
  have a := (support ..).mp ((exact_iff ..).mpr part) i e
  have b := (h i 1).1
  unfold supp at a ⊢
  revert a b
  cases (u i).get 1 <;> cases (v i).get 1 <;> decide

-- No extra stored total or independent result mask in the interface.
abbrev Placement := Uses → Uses
abbrev Answer := Placement → Pair
def recover (a : Answer) : Uses := total (a id)
abbrev Good (D : Fams) (S : Scope) (t : Expr) :=
  Shared.Good D S t ⟨Answer,recover⟩

def distribute (b : DualUse.Bill) : Answer := fun F => cut (supp b.2) (F b.1.den)
theorem recover_eq (b : DualUse.Bill) : recover (distribute b) = b.1.den :=
  restore ..

def collect {p : M1.Total.Rule Uses} (v : DualUse.Both p) : Via recover p :=
  ⟨v.run.map distribute,by
    intro u
    rw [Option.map_map,show recover ∘ distribute = DualUse.den from funext recover_eq]
    exact v.iff_run u⟩

variable {D : Fams} {S : Scope} {t : Expr}

def derive (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) : Good D S t :=
  let g := DualUse.ofVisit v env
  ⟨g.out,g.eq,g.ty,g.typed,g.formed,fun live => collect (g.use live)⟩

theorem projection (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) (live : Bool) :
    ((derive v env).use live).run.map recover = (v.good.use live).run.map Sparse.den := by
  simp only [derive,collect,Option.map_map]
  rw [show recover ∘ distribute = DualUse.den from funext recover_eq]
  exact DualUse.sameBill _ _

theorem conservation (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {live a}
    (hit : ((derive v env).use live).run = some a) :
    Admit D S live t (recover a) ∧
    ∀ F, total (a F) = F (recover a) ∧ ∀ i, (a F).1 i = 0 ∨ (a F).2 i = 0 := by
  refine ⟨(((derive v env).use live).iff_run _).mp (by rw [hit]; rfl),?_⟩
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  intro F
  rw [recover_eq]
  exact ⟨restore ..,separate _ _⟩

-- When names and placed positions coincide, return the pair itself.
-- Also a valid split of the source bill in general, but the semantic
-- statement below then requires Pays D S id or an aligned paid witness.
def direct (g : Good D S t) : Shared.Good D S t ⟨Pair,total⟩ :=
  ⟨g.out,g.eq,g.ty,g.typed,g.formed,fun live =>
    ⟨(g.use live).run.map (fun a => a id),fun u => by
      rw [Option.map_map]; exact (g.use live).iff_run u⟩⟩

def Realizes (p : Pair) (u : Uses) (m : ReadSub.Mask) : Prop :=
  total p = u ∧ supp p.1 = m ∧ ∀ i, p.1 i = 0 ∨ p.2 i = 0

theorem realized {p : Pair} {u m} (e : Realizes p u m) : UseSplit.Part u m :=
  ⟨p.1,p.2,e.1.symm,e.2.1⟩

-- This statement distinguishes the placed upper bound from the exact
-- paid use. They have the same retained support even under reuse.
theorem placed (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {a}
    (hit : ((derive v env).use true).run = some a)
    {F : Placement} {z u} (p : Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ t) z u)
    (bound : Within u (F (recover a))) :
    let m := (need z).ask true
    Realizes (a F) (F (recover a)) m ∧ Realizes (cut m u) u m ∧
    Within (cut m u).1 (a F).1 ∧ Within (cut m u).2 (a F).2 := by
  obtain ⟨⟨cost,r⟩,run,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨eq,part⟩ := DualUse.seed v env run p
  rw [recover_eq] at bound ⊢
  dsimp only [distribute]
  rw [← eq]
  exact ⟨⟨restore ..,liftPart bound part,separate _ _⟩,
    ⟨restore ..,(exact_iff ..).mpr part,separate _ _⟩,smaller bound _⟩

theorem checked (tab : Tabled D) (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {a}
    (hit : ((derive v env).use true).run = some a)
    {F : Placement} (pay : OneContext.Pays D S F)
    (src : Usage.Upper S.frame (recover a))
    (dst : Usage.Upper (Param.frame D.sig S.ctx) (F (recover a))) :
    ∃ u z, Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ t) z u ∧
      Within u (F (recover a)) ∧
      Realizes (a F) (F (recover a)) ((need z).ask true) := by
  have admit := (conservation v env hit).1
  obtain ⟨u,sp,bound⟩ := admit.pays tab.table.2.ready rfl v.good.has pay src dst
  obtain ⟨z,p⟩ := erasePaid (by simp [flat,tab.table.2.closed]) sp
  exact ⟨u,z,p,bound,(placed v env hit p bound).1⟩

-- A source name stands for two different placed inputs. A consumer
-- selects just the first. No split whatsoever on names (even with
-- overlapping grades) can produce that support by forwarding both parts.
def expand : Placement := Usage.replaceTop (plus (delta 0) (delta 1))

theorem no_forward :
    ¬ ∃ p : Pair, total p = delta 0 ∧ supp (expand p.1) = supp (delta 0) := by
  rintro ⟨⟨k,r⟩,eq,h⟩
  have e : (k 1).get 1 = 0 := by
    have a := congrArg (fun u : Uses => (u 1).get 1) eq
    change (k 1).get 1 + (r 1).get 1 = 0 at a
    revert a
    cases (k 1).get 1 <;> cases (r 1).get 1 <;> decide
  change supp (Usage.replaceTop _ k) = _ at h
  rw [ResultSub.subst] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have z : supp k 1 = false := by simp [supp,e]; rfl
  change ((supp k 0 && true) || supp k 1) = true at a
  change ((supp k 0 && true) || supp k 2) = false at b
  simp [z] at a
  simp [a] at b

theorem after_expand :
    Realizes (cut (supp (delta 0)) (expand (delta 0)))
      (expand (delta 0)) (supp (delta 0)) := by
  refine ⟨restore ..,(support ..).mpr ?_,separate _ _⟩
  intro i h
  have e : i = 0 := by
    apply Classical.byContradiction; intro ne
    simp [supp,delta,Ne.symm ne] at h; cases h
  subst i; rfl

theorem aligned (tab : Tabled D) (v : WalkWith.Visit D S t)
    (env : WalkWith.Bindings DirectResult.Source D.sig S) {p : Pair}
    (hit : ((direct (derive v env)).use true).run = some p)
    (pay : OneContext.Pays D S id)
    (src : Usage.Upper S.frame (total p))
    (dst : Usage.Upper (Param.frame D.sig S.ctx) (total p)) :
    Admit D S true t (total p) ∧
    ∃ u z, Yuta.Memory.Paid (flat D.sig) S.ctx (S.at_ t) z u ∧
      Within u (total p) ∧ Realizes p (total p) ((need z).ask true) := by
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨(conservation v env h).1, checked tab v env h pay src dst⟩

-- In one context we can combine pairs themselves. Under reuse, simple
-- componentwise addition may charge one slot on both sides. Put the
-- entire grade on the retained side whenever either child retains it.
def merge (p q : Pair) : Pair :=
  cut (ReadSub.both (supp p.1) (supp q.1)) (plus (total p) (total q))

theorem merge_ok (p q : Pair) :
    Realizes (merge p q) (plus (total p) (total q))
      (ReadSub.both (supp p.1) (supp q.1)) := by
  refine ⟨restore ..,(exact_iff ..).mpr ?_,separate _ _⟩
  exact UseSplit.Part.add ⟨p.1,p.2,rfl,rfl⟩ ⟨q.1,q.2,rfl,rfl⟩

theorem exchange (p q : Pair) : merge p q = merge q p := by
  have e : ReadSub.both (supp p.1) (supp q.1) = ReadSub.both (supp q.1) (supp p.1) :=
    funext fun i => Bool.or_comm _ _
  unfold merge
  rw [e,plusComm]

def scale (b : YutaUsage.Grant) (p : Pair) : Pair :=
  (times b.weight p.1,times b.weight p.2)
def opened (e : Expr) (p : Pair) : Pair :=
  if DirectResult.variableHead e then (UK3.zero,total p) else p

theorem open_total (e : Expr) (p : Pair) : total (opened e p) = total p := by
  unfold opened
  split
  · exact zeroPlus _
  · rfl

def applyPair (e : Expr) (b : YutaUsage.Grant) (p q : Pair) :=
  merge (opened e p) (scale b q)

theorem app_ok (e : Expr) (b : YutaUsage.Grant) (p q : Pair) :
    Realizes (applyPair e b p q) (plus (total p) (times b.weight (total q)))
      (ReadSub.both (DirectResult.fromHead e (supp p.1))
        (if b.live then supp q.1 else ReadSub.zero)) := by
  have f : supp (opened e p).1 = DirectResult.fromHead e (supp p.1) := by
    unfold opened DirectResult.fromHead; split <;> rfl
  have g : total (scale b q) = times b.weight (total q) := (scaleAdd ..).symm
  have a := merge_ok (opened e p) (scale b q)
  rw [open_total,g,f,show supp (scale b q).1 = _ from DualUse.weight b q.1] at a
  exact a

-- The cost arithmetic of the application premise itself. The function
-- head, argument mode and Gives check still belong to the enclosing rule.
open M1.Total (Rule yields)
def app {p q : Rule Uses} (e : Expr) (b : YutaUsage.Grant)
    (fn : Via total p) (arg : Via total q) :
    Via total (p >>>= fun u => q >>>= fun v => yields (plus u (times b.weight v))) :=
  Via.seq fn fun x u hu => Via.seq arg fun y v hv =>
    Via.done (x := plus u (times b.weight v)) (applyPair e b x y)
      (by subst u v; exact (app_ok e b x y).1)

theorem app_run {p q : Rule Uses} (e : Expr) (b : YutaUsage.Grant)
    (fn : Via total p) (arg : Via total q) :
    (app e b fn arg).run = fn.run.bind fun x => arg.run.map fun y => applyPair e b x y := by
  change (fn.run.bind fun x => arg.run.bind fun y => some _) = _
  cases fn.run <;> cases arg.run <;> rfl

#print axioms checked
#print axioms aligned
#print axioms no_forward
#print axioms merge_ok
#print axioms app_ok
end SplitUse
