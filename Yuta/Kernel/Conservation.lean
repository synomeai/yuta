import Yuta.Kernel.Budget
import Yuta.Kernel.Spending
import Yuta.Kernel.SigAction
namespace Yuta.Metatheory
open Yuta.Term Expr
open YutaUsage (D Q Fits Mode Rig rank)

variable {d : Env} {s : Sub} {g h : Ctx} {F : Uses → Uses}

@[simp] theorem plusZero (u : Uses) : plus u zero = u :=
  funext fun _ => by unfold plus zero; rw [Rig.ac,Rig.za]
@[simp] theorem zeroPlus (u : Uses) : plus zero u = u := funext fun _ => Rig.za _
theorem plusAssoc (u v w : Uses) : plus (plus u v) w = plus u (plus v w) :=
  funext fun _ => Rig.aa _ _ _
theorem plusComm (u v : Uses) : plus u v = plus v u := funext fun _ => Rig.ac _ _
theorem plusLeft (u v w : Uses) : plus u (plus v w) = plus v (plus u w) := by
  rw [← plusAssoc,plusComm u,plusAssoc]
theorem scaleAdd (a : D) (u v : Uses) :
    times a (plus u v) = plus (times a u) (times a v) := funext fun _ => Rig.dist _ _ _

theorem deltaSucc (i : Nat) : delta (i+1) = insert (delta i) := by
  funext j
  cases j <;> simp [delta,insert,push] <;> rfl

theorem extendInsert (u : Uses) : extend F (insert u) = insert (F u) := rfl

/-! ## One theorem for usage

`N` marks the resources whose image has to be paid for. A variable or a global
that is only mentioned in types needs a typed image but no resource derivation. -/

def beyond (N : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => N i

/-- Every resource that `u` really uses is marked. -/
def Live (N : Nat → Prop) (u : Uses) := ∀ i, (u i).get 0 ≠ 0 → N i

namespace Live
variable {N : Nat → Prop} {u v : Uses}
theorem left (l : Live N (plus u v)) : Live N u :=
  fun i n => l i (Q.nonzero (Q.le_add _ _) n)
theorem right (l : Live N (plus u v)) : Live N v :=
  (plusComm u v ▸ l : Live N (plus v u)).left
theorem arg {m : Mode} (l : Live N (times m.weight u)) (c : m.consumes = true) : Live N u :=
  fun i n => l i (Q.nonzero (Q.le_mul (m.consumes_iff.mp c) _) n)
theorem arm {ms} (l : Live N v) (p : Pays ms u v) : Live N u :=
  fun i n => l i (Q.nonzero (p i 0).le n)
theorem bind (l : Live N (tail u)) : Live (beyond N) u
  | 0,_ => trivial
  | i+1,n => l i n
theorem all : Live (fun _ => True) u := fun _ _ => trivial
end Live

theorem fieldModes {θ : SigMap} (key : String) (r : Row) :
    ((θ.row r).fields.map (Field.binding (θ.fam key))).map Binder.mode =
      (r.fields.map (Field.binding key)).map Binder.mode := by
  simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding,SigMap.binder]

theorem deltaHead (l : Linear F) : extend F (delta 0) = delta 0 := by
  have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
  unfold extend
  rw [z,l.empty]
  funext j
  cases j with
  | zero => rfl
  | succ j => change zero j = _; simp [zero,delta]

variable {key : String} {p : Routes} {m : Expr} {bs : List Expr}

def calls (k : Uses) : List Mode → Uses
  | [] => zero
  | b::ms => plus (times b.weight k) (calls k ms)

theorem sameRec {fs bits m' s s' t t'}
    (a : grow key m s fs bits = .ok t) (b : grow key m' s' fs bits = .ok t')
    (e : s.recursive = s'.recursive) : t.recursive = t'.recursive := by
  induction fs generalizing bits s s' with
  | nil =>
    cases bits with
    | nil => rw [grow] at a b; cases a; cases b; exact e
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false => rw [grow] at a b; exact ih a b e
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child => rw [grow] at a b; exact ih a b (congrArg (List.cons _) e)

theorem built {row bits s} (ok : branchScope key row bits m = .ok s) :
    grow key m {} row.fields bits = .ok s ∧ bits.length = row.fields.length := by
  unfold branchScope at ok
  rw [bindOK] at ok
  obtain ⟨_,h,t⟩ := ok
  simp only at t
  split at t
  · rename_i he
    cases t
    simp at he
    exact ⟨h,he.1.1⟩
  · contradiction

theorem chargeEq (k : Uses) (ms : List Mode) (i : Nat) (c : Fin 2) :
    rank (((calls k ms) i).get c) = min 2 (descentCost ms c * rank ((k i).get c)) := by
  induction ms with
  | nil => simp [descentCost]; rfl
  | cons b ms ih =>
    change rank (b.weight.get c * (k i).get c + ((calls k ms) i).get c) = _
    rw [YutaUsage.rank_add,YutaUsage.rank_mul,ih]
    unfold descentCost
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

theorem withinCharge {ms w k} (h : Pays ms w k) (u : Uses) :
    Within (plus w (plus u (calls k ms))) (plus u k) := by
  rw [plusLeft]
  intro i c
  have cost := h i c
  have eq := chargeEq k ms i c
  unfold FitsArm at cost
  change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) ≤
    rank ((u i).get c + (k i).get c) ∧ _
  constructor
  · simp only [YutaUsage.rank_add]; omega
  · intro l
    apply YutaUsage.rank_injective
    change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) =
      rank ((u i).get c + (k i).get c)
    change rank ((u i).get c + (k i).get c) ≤ 1 at l
    simp only [YutaUsage.rank_add] at l ⊢
    omega

/-- `F` moves the local variables and leaves the constants alone. -/
structure Policy {α : Type} (xs : List α) (binding : α → Binder) (g h : Ctx) (F : Uses → Uses) : Prop where
  linear : Linear F
  globals : ∀ a i, (a,i) ∈ xs.zipIdx → F (delta (g.length+i)) = delta (h.length+i)
  capture : ∀ u, Capture (g ++ xs.map binding) u → Capture (h ++ xs.map binding) (F u)

theorem captureNext {b c : Binder} (m : c.mode = b.mode)
    (k : ∀ u, Capture g u → Capture h (F u)) (u : Uses)
    (cap : Capture (b::g) u) : Capture (c::h) (extend F u) := by
  intro i v found
  cases i with
  | zero =>
    simp at found
    subst v
    rw [m]; exact cap 0 b rfl
  | succ i => exact k (tail u) (fun j c e => cap (j+1) c e) i v found

variable {α : Type} {xs : List α} {binding : α → Binder}

theorem Policy.next (p : Policy xs binding g h F) {b c : Binder} (m : c.mode = b.mode) : Policy xs binding (b::g) (c::h) (extend F) := by
  refine ⟨p.linear.extendUp,?_,captureNext m p.capture⟩
  intro e i mem
  simp only [List.length_cons,Nat.succ_add,deltaSucc,extendInsert,p.globals e i mem]

theorem Policy.insertion (g : Ctx) (b : Binder) : Policy xs binding g (b::g) insert := by
  refine ⟨insertLinear,?_,?_⟩
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc]
  · intro u cap i v found
    cases i with
    | zero => exact Or.inr rfl
    | succ i => exact cap i v found

end Yuta.Metatheory
