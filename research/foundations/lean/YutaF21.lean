import Foundations.Behavior

namespace Yuta.F21
open Behavior

abbrev Mask (F : Type) := F → Prop
variable {F K : Type}
def sub (a b : Mask F) := ∀ f, a f → b f
def union (a b : Mask F) : Mask F := fun f => a f ∨ b f
def fits (d w r : Mask F) := sub (union d w) r

-- The first hole ranges over complete producers. No producer means the
-- universal residual is vacuous, so demand a witness for the legacy data.
def connect (d w r : Mask F) : Option (Mask F × Mask F) := some (union d w,r)
def reads (p : Mask F × Mask F) := sub p.1 p.2
def possible (P : Mask F → Prop) : Mask F := fun f => ∃ w, P w ∧ w f

theorem inferReader (d r : Mask F) (P : Mask F → Prop) (live : ∃ w, P w) :
    Behavior.residual (connect d) P reads r ↔ fits d (possible P) r := by
  constructor
  · intro h f hf
    rcases hf with hd | ⟨w,hw,e⟩
    · obtain ⟨w,hw⟩ := live
      exact (show fits d w r from h w hw) f (.inl hd)
    · exact (show fits d w r from h w hw) f (.inr e)
  · intro h w hw
    change fits d w r
    intro f e
    exact h f (Or.imp_right (fun t => ⟨w,hw,t⟩) e)

theorem split (d w r : Mask F) :
    fits d w r ↔ sub d r ∧ sub w r :=
  ⟨fun h => ⟨fun f e => h f (.inl e), fun f e => h f (.inr e)⟩,
   fun ⟨a,b⟩ f e => e.elim (a f) (b f)⟩

-- k is a shared upper bound. Every triple inside one block is safe.
theorem cover (d w r : Mask F) :
    fits d w r ↔ ∃ k, sub d k ∧ sub w k ∧ sub k r := by
  constructor
  · exact fun h => ⟨union d w,fun _ e => .inl e,fun _ e => .inr e,h⟩
  · exact fun ⟨_,a,b,c⟩ f e => c f (e.elim (a f) (b f))

-- For fixed d the irreducible labels are precisely the supersets of d
-- in number. All masks, including an inactive writer, are permitted.
abbrev Supers (d : Mask F) := {k : Mask F // sub d k}
theorem upper (d w r : Mask F) :
    fits d w r ↔ ∃ k : Supers d, sub w k.val ∧ sub k.val r := by
  rw [cover]
  exact ⟨fun ⟨k,a,b,c⟩ => ⟨⟨k,a⟩,b,c⟩,fun ⟨k,b,c⟩ => ⟨k.val,k.property,b,c⟩⟩

theorem lower (d : Mask F) (L R : K → Mask F → Prop)
    (exactly : ∀ w r, fits d w r ↔ ∃ k, L k w ∧ R k r) :
    ∃ label : Supers d → K, Function.Injective label := by
  have diag (x : Supers d) := (exactly x.val x.val).mp
    ((split ..).mpr ⟨x.property,fun _ h => h⟩)
  let tag := fun x => Classical.choose (diag x)
  have cross (x y : Supers d) (e : tag x = tag y) : sub x.val y.val := by
    have l : L (tag x) x.val := (Classical.choose_spec (diag x)).1
    rw [e] at l
    exact ((split ..).mp ((exactly _ _).mpr
      ⟨tag y,l,(Classical.choose_spec (diag y)).2⟩)).2
  refine ⟨tag,fun {x y} e => Subtype.ext (funext fun f => ?_)⟩
  exact propext ⟨cross x y e f,cross y x e.symm f⟩

-- Observational equivalence with all possible readers.
theorem opaqueExact (d w v : Mask F) :
    (∀ r, fits d w r ↔ fits d v r) ↔ union d w = union d v := by
  constructor
  · intro h
    have a := (h (union d v)).mpr (fun _ t => t)
    have b := (h (union d w)).mp (fun _ t => t)
    exact funext fun f => propext ⟨a f,b f⟩
  · intro h r
    unfold fits
    rw [h]

theorem replaceWriter (d w v : Mask F) :
    (∀ r, fits d w r → fits d v r) ↔ sub (union d v) (union d w) :=
  ⟨fun h => h _ (fun _ t => t),fun h _ old f e => old f (h f e)⟩

-- An exact two-sided incremental check; additions can coincide with removals.
theorem delta {old r : Mask F} (ok : sub old r) (new s : Mask F) :
    sub new s ↔ (∀ f, new f → ¬old f → s f) ∧
                (∀ f, r f → ¬s f → ¬new f) := by
  constructor
  · exact fun h => ⟨fun f e _ => h f e,fun f _ n e => n (h f e)⟩
  · rintro ⟨a,b⟩ f e
    by_cases o : old f
    · exact Classical.byContradiction (fun n => b f (ok f o) n e)
    · exact a f e o

-- Independent certificates for tags and payloads. Only reachable formats matter.
theorem roundTrip {V B : Type} (need support : Mask F)
    (enc : F → V → B) (dec : F → B → Option V)
    (compatible : sub need support)
    (cert : ∀ f, support f → ∀ v, dec f (enc f v) = some v) :
    ∀ f, need f → ∀ v, dec f (enc f v) = some v :=
  fun f h => cert f (compatible f h)

-- The whole goal is representable by pair predicates iff the join of
-- the three binary projections does not introduce a spurious triple.
def joined {X Y Z : Type} (S : X → Y → Z → Prop) (x : X) (y : Y) (z : Z) :=
  (∃ c, S x y c) ∧ (∃ b, S x b z) ∧ (∃ a, S a y z)

theorem decompose {X Y Z : Type} (S : X → Y → Z → Prop) :
    (∃ (P : X → Y → Prop) (Q : X → Z → Prop) (R : Y → Z → Prop), ∀ x y z, S x y z ↔ P x y ∧ Q x z ∧ R y z) ↔
    ∀ x y z, joined S x y z → S x y z := by
  constructor
  · rintro ⟨P,Q,R,h⟩ x y z ⟨⟨c,e⟩,⟨b,f⟩,⟨a,g⟩⟩
    exact (h x y z).mpr ⟨((h _ _ _).mp e).1,((h _ _ _).mp f).2.1,((h _ _ _).mp g).2.2⟩
  · intro h
    exact ⟨fun x y => ∃ c, S x y c,fun x z => ∃ b, S x b z,fun y z => ∃ a, S a y z,
      fun x y z => ⟨fun e => ⟨⟨z,e⟩,⟨y,e⟩,⟨x,e⟩⟩,h x y z⟩⟩

def parity (w m r : Bool) := (w ^^ m) = r
theorem spurious : joined parity false false true ∧ ¬ parity false false true :=
  ⟨⟨⟨false,rfl⟩,⟨true,rfl⟩,⟨true,rfl⟩⟩,by unfold parity; decide⟩
end Yuta.F21

namespace Yuta.F21.Store
variable {A B : Type}

inductive Record (A B : Type) where
  | old (v : A)
  | fresh (b : B)
structure State (A B : Type) where
  live : Record A B
  staged : Option B
inductive Op (A : Type) where
  | read | write (a : A) | prepare | publish | crash

def value (dec : B → A) : Record A B → A
  | .old a => a
  | .fresh b => dec b

def valid (dec : B → A) (s : State A B) (a : A) :=
  value dec s.live = a ∧ ∀ b, s.staged = some b → dec b = a

-- Acknowledged writes invalidate any pending copy. Publication is atomic.
def applyOp (enc : A → B) (dec : B → A) (s : State A B) : Op A → State A B
  | .read => s
  | .write a => ⟨.fresh (enc a), none⟩
  | .prepare => ⟨s.live,some (enc (value dec s.live))⟩
  | .publish => match s.staged with
    | none => s
    | some b => ⟨.fresh b,none⟩
  | .crash => ⟨s.live,none⟩

def logical (a : A) : Op A → A
  | .write x => x
  | _ => a

variable (enc : A → B) (dec : B → A)
theorem step (law : ∀ a, dec (enc a) = a) (o : Op A) {s : State A B} {a : A}
    (h : valid dec s a) : valid dec (applyOp enc dec s o) (logical a o) := by
  cases o with
  | read => exact h
  | write x => exact ⟨law x,by simp [applyOp]⟩
  | crash => exact ⟨h.1,by simp [applyOp]⟩
  | prepare => simp [valid,applyOp,logical,law,h.1]
  | publish =>
    cases e : s.staged with
    | none => simpa [applyOp,e,logical] using h
    | some b => simp [valid,applyOp,e,logical,value,h.2 b e]

def readsFrom (s : State A B) : List (Op A) → List A
  | [] => []
  | o :: os =>
    let rest := readsFrom (applyOp enc dec s o) os
    match o with
    | .read => value dec s.live :: rest
    | _ => rest

def expected (a : A) : List (Op A) → List A
  | [] => []
  | o :: os =>
    let rest := expected (logical a o) os
    match o with
    | .read => a :: rest
    | _ => rest

theorem trace (law : ∀ a, dec (enc a) = a) (os : List (Op A))
    {s : State A B} {a : A} (h : valid dec s a) :
    readsFrom enc dec s os = expected a os := by
  induction os generalizing s a with
  | nil => rfl
  | cons o os ih =>
    have t := ih (step enc dec law o h)
    cases o <;> simp only [readsFrom,expected,t,h.1]

theorem resume (s : State A B) :
    applyOp enc dec (applyOp enc dec (applyOp enc dec s .crash) .prepare) .publish =
    ⟨.fresh (enc (value dec s.live)),none⟩ := rfl

theorem retryIdempotent (law : ∀ a, dec (enc a) = a) (s : State A B) :
    let recover := fun x => applyOp enc dec (applyOp enc dec (applyOp enc dec x .crash) .prepare) .publish
    recover (recover s) = recover s := by
  simp [resume,value,law]
end Yuta.F21.Store

namespace Yuta.F21.Flow
-- For one format, declare roots and propagating dependency edges. Finite
-- evidence prevents a cycle from justifying its own unsupported claim.
variable {X : Type}
inductive Reach (seed : X → Prop) (edge : X → X → Prop) : X → Prop where
  | start {x} : seed x → Reach seed edge x
  | hop {x y} : Reach seed edge x → edge x y → Reach seed edge y

variable {a b affected : X → Prop} {e f : X → X → Prop}

-- Affected includes every changed root and head of every changed edge.
-- Outside nodes have the same incoming edges, all from outside.
def Stable (a b : X → Prop) (e f : X → X → Prop) (affected : X → Prop) :=
  ∀ y, ¬affected y → (a y ↔ b y) ∧
    ∀ x, (e x y ↔ f x y) ∧ (e x y → ¬affected x)

theorem outsideOne (stable : Stable a b e f affected) {y}
    (h : Reach a e y) (out : ¬affected y) : Reach b f y := by
  induction h with
  | start r => exact .start ((stable _ out).1.mp r)
  | hop _ edge ih =>
    obtain ⟨eq,back⟩ := (stable _ out).2 _
    exact .hop (ih (back edge)) (eq.mp edge)

theorem outside (stable : Stable a b e f affected) {y} (out : ¬affected y) :
    Reach a e y ↔ Reach b f y := by
  refine ⟨fun h => outsideOne stable h out,fun h => outsideOne ?_ h out⟩
  intro z hz
  obtain ⟨roots,edges⟩ := stable z hz
  exact ⟨roots.symm,fun x => ⟨(edges x).1.symm,fun t => (edges x).2 ((edges x).1.mpr t)⟩⟩

def base (a b : X → Prop) (e : X → X → Prop) (affected : X → Prop) (x : X) :=
  (¬affected x ∧ Reach a e x) ∨ (affected x ∧ b x)

-- Reuse the outside result, start the inside empty except for new roots,
-- and only traverse edges whose targets lie in the chosen region.
theorem incremental (stable : Stable a b e f affected) (y : X) :
    Reach (base a b e affected) (fun x z => f x z ∧ affected z) y ↔ Reach b f y := by
  constructor
  · intro h
    induction h with
    | start root =>
      rcases root with ⟨out,h⟩|⟨_,h⟩
      · exact (outside stable out).mp h
      · exact .start h
    | hop _ t ih => exact .hop ih t.1
  · intro h
    induction h with
    | @start z s =>
      by_cases c : affected z
      · exact .start (.inr ⟨c,s⟩)
      · exact .start (.inl ⟨c,(outside stable c).mpr (.start s)⟩)
    | @hop x z hx edge ih =>
      by_cases c : affected z
      · exact .hop ih ⟨edge,c⟩
      · exact .start (.inl ⟨c,(outside stable c).mpr (.hop hx edge)⟩)
end Yuta.F21.Flow

#print axioms Yuta.F21.lower
#print axioms Yuta.F21.decompose
#print axioms Yuta.F21.Store.trace
#print axioms Yuta.F21.Flow.incremental

namespace Yuta.F21
-- A deterministic producer summary cannot depend on which receiver was chosen.
-- Its minimal distinctions are the rows of the compatibility relation.
variable {I J K : Type}

def summary (S : I → J → Prop) (tag : I → K) :=
  ∃ test : K → J → Prop, ∀ i j, S i j ↔ test (tag i) j

theorem canonical (S : I → J → Prop) (tag : I → K) :
    summary S tag ↔ ∀ i i', tag i = tag i' → S i = S i' := by
  constructor
  · rintro ⟨t,h⟩ i j e
    funext r
    exact propext ((h i r).trans (e.symm ▸ (h j r).symm :
      t (tag i) r ↔ S j r))
  · intro h
    refine ⟨fun k r => ∃ i, tag i = k ∧ S i r,fun i r => ?_⟩
    constructor
    · exact fun t => ⟨i,rfl,t⟩
    · rintro ⟨j,e,t⟩
      rw [← h j i e]
      exact t

theorem paritySummary :
    summary (fun p : Bool × Bool => parity p.1 p.2) (fun p => p.1 ^^ p.2) :=
  ⟨fun k r => k = r,fun _ _ => Iff.rfl⟩

theorem parityNeedsBit (tag : Bool × Bool → K)
    (ok : summary (fun p => parity p.1 p.2) tag) :
    tag (false,false) ≠ tag (false,true) := by
  intro h
  have eq := (canonical _ tag).mp ok _ _ h
  have bad : parity false true false := (congrFun eq false).mp rfl
  exact Bool.noConfusion bad
end Yuta.F21
