import Yuta.Surface.Mates

/-! Look only for global names that survive erasure. Keep the order of
the environment, including repeated entries with different types. -/
namespace Surface.Telling
open UK2 OneContext.Many Std

variable {α : Type} (add : Expr → α → α)

mutual
def visit (t : Expr) (z : α) : α :=
  add t <| match t with
  | .univ _ | .var _ | .global _ => z
  | .lam _ _ _ b => visit b z
  | .pi _ _ a b | .sigma _ _ a b | .app a b | .pack _ a b | .split a _ b =>
    visit a (visit b z)
  | .fam _ xs | .intro _ _ xs => visits xs z
  | .elim _ _ _ bs x => visits bs (visit x z)
def visits : List Expr → α → α
  | [],z => z
  | x::xs,z => visit x (visits xs z)
end

def keep (t : Expr) (z : List String) :=
  match t with
  | .global k => k::z
  | _ => z

theorem contains (k : String) (t z) :
    (visit keep t z).contains k = (anyGlobal (· == k) (erase t) || z.contains k) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ z,
    (visits keep xs z).contains k =
      (((xs.map erase).map (UK3.mentions (· == k))).any id || z.contains k)) generalizing z with
  | _ => simp only [visit, visits, keep, *, erase, anyGlobal, UK3.mentions, List.map_cons,
      List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_assoc, Bool.false_or] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq]; grind)

def check (w : World) (used : Names.Counts) (fns : HashMap String FnEntry) (g : Entry) :=
  used.contains g.name &&
    fns[(g.name.splitOn "[").head!]?.any (·.decl.law) && !w.silent g.binding.ty

def test (w : World) (ks : List String) :=
  check w (Names.counts ks) (Names.index w.fns)

def message (what : String) (g : Entry) :=
  s!"{what} uses the law {short g.name}, which gives a value: another proof could give another one. Only an equation can be used from a law; write {short g.name} with fn to use what it gives"

def fast (w : World) (what : String) (t : Expr) : Option String :=
  let ks := visit keep t []
  if ks.isEmpty then none else (w.env.globals.find? (check w (Names.counts ks) (Names.index w.fns))).map (message what)

@[csimp] theorem telling_eq : @World.telling = @fast := by
  funext w what t
  have e : test w (visit keep t []) = fun g =>
      (w.fns.lookup (g.name.splitOn "[").head!).any (·.decl.law) &&
      anyGlobal (· == g.name) (erase t) && !w.silent g.binding.ty := by
    funext g
    simp only [test,check]
    rw [Names.index_eq,Bool.and_comm (x := (Names.counts _).contains _)]
    have h := contains g.name t []
    simp only [List.contains_nil,Bool.or_false] at h
    rw [← h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, HashMap.contains_iff_mem, Names.mem_counts, List.contains_iff_mem]
  unfold World.telling fast
  dsimp only
  change _ = if (visit keep t []).isEmpty then none else
    (w.env.globals.find? (test w (visit keep t []))).map (message what)
  rw [← e]
  cases visit keep t [] with
  | nil => simp [test,check,HashMap.contains_iff_mem,Names.mem_counts]
  | cons => rfl

open Param.IdleTest

def charge (t : Expr) (z : List String × Nat) := (keep t z.1,z.2+1)

def Bound (out z : List String × Nat) (ks : List String) (n : Nat) : Prop :=
  out.1 = ks ∧ out.2 ≤ z.2+n ∧ out.1.length ≤ z.1.length+n

theorem visit_le (t z) : Bound (visit charge t z) z (visit keep t z.1) (size t) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ z,
    Bound (visits charge xs z) z (visits keep xs z.1) (listSize xs)) generalizing z with
  | _ =>
    simp only [visit, visits, size, listSize, charge, keep, Bound, List.length_cons]
    grind only [Bound]

def findCount (p : Entry → Bool) : List Entry → Option Entry × Nat
  | [] => (none,0)
  | g::gs => if p g then (some g,1) else
      let r := findCount p gs
      (r.1,r.2+1)

theorem find_le (p gs) :
    (findCount p gs).1 = gs.find? p ∧ (findCount p gs).2 ≤ gs.length := by
  induction gs with
  | nil => simp [findCount]
  | cons g gs ih => cases h : p g <;> simp [findCount,h,ih]

def counted (w : World) (what : String) (t : Expr) :=
  let (ks,n) := visit charge t ([],0)
  if ks.isEmpty then (none,n) else
    let (g,m) := findCount (test w ks) w.env.globals
    (g.map (message what),n+2*ks.length+2*w.fns.length+m)

theorem counted_ok (w what t) :
    (counted w what t).1 = fast w what t ∧
    (counted w what t).2 ≤ 3*size t+2*w.fns.length+w.env.globals.length := by
  have ⟨a,b,c⟩ := visit_le t ([],0)
  have ⟨d,e⟩ := find_le (test w (visit keep t [])) w.env.globals
  simp only [test] at d e
  simp only [counted,fast,a,d,test]
  simp at b c
  rw [← a] at d e
  split <;> simp only [true_and, ← a] <;> omega

end Surface.Telling
