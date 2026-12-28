import Yuta.Kernel.Parameters.Idle

/-! A tree step covers a constructor and its index arithmetic. Count both
possible outcomes of the address sample. Cache requests are bounded
separately, independently of which nodes are exclusive or already cached. -/
namespace Param.IdleTest
open UK2 UK2.Shared

structure Count where
  answer : Bool
  steps : Nat
  tables : Nat

def pass (b n : Nat) (t : Expr) : Count :=
  match tree 0 n b t with
  | .done r v => ⟨v,b-r,0⟩
  | .exhausted => ⟨value (sharedScan n 0 n t),b,1⟩

theorem pass_eq (b n t) : (pass b n t).answer = run b n t := by
  unfold pass run
  cases tree 0 n b t <;> rfl

theorem pass_le (b n t) : (pass b n t).steps ≤ min (size t) b := by
  have h := tree_ok 0 n b t
  unfold pass
  cases e : tree 0 n b t <;> rw [e] at h <;> simp only [Valid] at h <;> simp <;> omega

/-- Charge one inspection per candidate, one comparison (including the child test) even on a
short circuit, and one step per list cell copied by append. -/
def probe : Nat → Expr → List (Expr × Expr) × Nat
  | 0,_ => ([],0)
  | h+1,t => match children t with
    | none => ([],1)
    | some (x,y) =>
      let a := probe h x
      let b := probe h y
      ((x,y)::(a.1 ++ b.1),2 + a.2 + b.2 + a.1.length)

def allowance : Nat → Nat
  | 0 => 0
  | h+1 => 2 + 2 * allowance h + (2^h - 1)

theorem probe_ok (h t) :
    (probe h t).1 = pairs h t ∧ (probe h t).1.length < 2^h ∧
    (probe h t).2 ≤ allowance h := by
  induction h generalizing t with
  | zero => simp [probe,pairs,allowance]
  | succ h ih =>
    rw [probe,pairs,allowance,Nat.pow_succ]
    cases he : children t with
    | none =>
      have : 0 < 2^h := Nat.pow_pos (by decide)
      refine ⟨rfl,?_,?_⟩ <;> simp only [List.length_nil] <;> omega
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨a,b,c⟩ := ih x
      obtain ⟨d,e,f⟩ := ih y
      refine ⟨?_,?_,?_⟩
      · simp only [a,d]
      · simp only [List.length_cons,List.length_append]; omega
      · dsimp only; omega

theorem probe_le (t) : (probe 8 t).2 ≤ 1279 := (probe_ok 8 t).2.2

/-- An address match can only select a pass, never change the answer. -/
def second (early : Bool) (n : Nat) (t : Expr) : Count :=
  if early then ⟨value (sharedScan n 0 n t),0,1⟩ else pass extended n t

def counted (early : Bool) (n : Nat) (t : Expr) : Count :=
  match tree 0 n budget t with
  | .done r v => ⟨v,budget-r,0⟩
  | .exhausted =>
    let c := second early n t
    ⟨c.answer,budget + (probe 8 t).2 + c.steps,c.tables⟩

theorem counted_eq (early n t) : (counted early n t).answer = idle n t := by
  unfold counted
  cases e : tree 0 n budget t with
  | done =>
    have h := run_eq budget n t
    simpa only [run,e] using h
  | exhausted =>
    cases early
    · exact (pass_eq ..).trans (run_eq ..)
    · rw [scan_eq]; exact sharedScan_eq _ _ _ _ (by omega)

theorem counted_fast (early n t) : (counted early n t).answer = idleFast n t :=
  (counted_eq ..).trans (congrFun (congrFun idle_eq n) t)

theorem counted_le (early n t) :
    (counted early n t).steps ≤ budget + 1279 + min (size t) extended := by
  have h := pass_le extended n t
  have p := probe_le t
  cases early <;> unfold counted <;> split <;> simp only [second,Bool.false_eq_true,
    ↓reduceIte] <;> omega

theorem small (early n t) (h : size t ≤ budget) :
    (counted early n t).tables = 0 ∧ (counted early n t).steps ≤ size t := by
  have v := tree_ok 0 n budget t
  unfold counted
  cases e : tree 0 n budget t <;> rw [e] at v <;> simp only [Valid] at v <;> simp <;> omega

theorem tables_le (early n t) : (counted early n t).tables ≤ 1 := by
  cases early <;> unfold counted <;> split <;> simp [second,pass] <;> split <;> simp

theorem restart (early n t) (h : (counted early n t).tables ≠ 0) :
    budget < size t ∧ (early = false → extended < size t) ∧
    (counted early n t).steps = budget + (probe 8 t).2 + (if early then 0 else extended) ∧
    (counted early n t).answer = value (sharedScan n 0 n t) := by
  have a := tree_ok 0 n budget t
  have b := tree_ok 0 n extended t
  unfold counted at *
  cases e : tree 0 n budget t with
  | done => simp [e] at h
  | exhausted =>
    rw [e] at a
    cases early
    · cases g : tree 0 n extended t <;> rw [g] at b <;>
        simp_all [second,pass,Valid]
    · exact ⟨a,by simp,rfl,rfl⟩

/- A plan supplies the outcome at each occurrence, not just at each
distinct key. Children get different paths even if they share an address.
On a hit v () stands for the certified value. Only requests are counted. -/
structure Access where
  exclusive : Bool
  hit : Bool

abbrev Plan := List Nat → Access

def bill (fuel : Nat) (app : Bool) (a : Access) (v : Unit → Nat) (body : Unit → Nat × Nat) :
    Nat × Nat :=
  if fuel = 0 then (v (),0)
  else if (a.exclusive || app) && (fuel-1) % 6 != 0 then body ()
  else if a.hit then (v (),1)
  else let r := body (); (r.1,r.2+1)

def merge (x y : Nat × Nat) : Nat × Nat := (min x.1 y.1,x.2+y.2)

variable (plan : Plan) (cap : Nat)

mutual
def billed (p : List Nat) (fuel d : Nat) : Expr → Nat × Nat
  | .var i => (if i < d then cap else min cap (i-d),0)
  | .global _ | .univ _ => (cap,0)
  | t@(.pi _ _ x y) | t@(.lam _ _ x y) | t@(.sigma _ _ x y) =>
    bill fuel false (plan p) (fun _ => least cap d t) fun _ =>
      merge (billed (0::p) (fuel-1) d x) (billed (1::p) (fuel-1) (d+1) y)
  | t@(.app x y) =>
    bill fuel true (plan p) (fun _ => least cap d t) fun _ =>
      merge (billed (0::p) (fuel-1) d x) (billed (1::p) (fuel-1) d y)
  | t@(.pack x y z) =>
    bill fuel false (plan p) (fun _ => least cap d t) fun _ =>
      merge (merge (billed (0::p) (fuel-1) d x) (billed (1::p) (fuel-1) d y))
        (billed (2::p) (fuel-1) d z)
  | t@(.split x y z) =>
    bill fuel false (plan p) (fun _ => least cap d t) fun _ =>
      merge (merge (billed (0::p) (fuel-1) d x) (billed (1::p) (fuel-1) (d+1) y))
        (billed (2::p) (fuel-1) (d+2) z)
  | t@(.fam _ xs) | t@(.intro _ _ xs) =>
    bill fuel false (plan p) (fun _ => least cap d t) fun _ => billedList (0::p) (fuel-1) d xs
  | t@(.elim _ _ m bs x) =>
    bill fuel false (plan p) (fun _ => least cap d t) fun _ =>
      merge (merge (billed (0::p) (fuel-1) d m) (billedList (1::p) (fuel-1) d bs))
        (billed (2::p) (fuel-1) d x)
def billedList (p : List Nat) (fuel d : Nat) : List Expr → Nat × Nat
  | [] => (cap,0)
  | x::xs => merge (billed (0::p) fuel d x) (billedList (1::p) fuel d xs)
end

private theorem bill_ok (fuel app a) (v : Unit → Nat) (body s) (h : (body ()).1 = v () ∧ (body ()).2 ≤ s) :
    (bill fuel app a v body).1 = v () ∧ (bill fuel app a v body).2 ≤ 1+s := by
  unfold bill
  split
  · simp
  split
  · exact ⟨h.1,by omega⟩
  split <;> simp [h.1] <;> omega

theorem billed_ok (p fuel d t) :
    (billed plan cap p fuel d t).1 = least cap d t ∧
    (billed plan cap p fuel d t).2 ≤ size t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ p fuel d,
      (billedList plan cap p fuel d xs).1 = (xs.map (least cap d)).foldr min cap ∧
      (billedList plan cap p fuel d xs).2 ≤ listSize xs) generalizing p fuel d with
  | var | global | univ | nil => simp [billed,billedList,size,listSize,least]
  | cons x xs a b =>
    rename_i p fuel d
    have u := a (0::p) fuel d
    have v := b (1::p) fuel d
    simp only [billedList,listSize,merge,List.map_cons,List.foldr_cons,u.1,v.1,true_and]
    omega
  | _ =>
    rw [billed,size]
    try simp only [Nat.add_assoc]
    apply bill_ok
    simp only [least,merge, *,true_and,Nat.add_assoc]
    repeat' first | apply Nat.add_le_add | (apply And.right; solve_by_elim)

theorem minimum_cost (p fuel d t) :
    (billed plan cap p fuel d t).1 = (value (minimum cap fuel d t)).val ∧
    (billed plan cap p fuel d t).2 ≤ size t := by
  rw [resultEq]
  exact billed_ok ..

def tableCount (k : Nat) (p : List Nat) : Nat → Expr → Bool × Nat
  | 0,t =>
    let r := billed plan cap p limit 0 t
    (decide (k ≤ r.1),r.2)
  | n+1,.lam _ _ a t =>
    if k = 0 then tableCount (k+1) (1::p) n t else
    let x := billed plan cap (0::p) limit 0 a
    if k > x.1 then (false,x.2) else
    let y := tableCount (k+1) (1::p) n t
    (y.1,x.2+y.2)
  | _,_ => (false,0)

theorem table_cost (k p n t) :
    (tableCount plan cap k p n t).1 = value (sharedScan cap k n t) ∧
    (tableCount plan cap k p n t).2 ≤ size t := by
  induction n generalizing k p t with
  | zero =>
    simp only [tableCount,sharedScan,valBind,valPure,resultEq,(billed_ok plan cap p limit 0 t).1]
    exact ⟨trivial,(billed_ok ..).2⟩
  | succ n ih =>
    cases t with
    | lam _ _ a t =>
      have x := billed_ok plan cap (0::p) limit 0 a
      have y := ih (k+1) (1::p) t
      by_cases h : k = 0
      · subst k
        simp only [tableCount,sharedScan,↓reduceIte,size,Nat.zero_add] at y ⊢
        exact ⟨y.1,by omega⟩
      simp only [tableCount,sharedScan,h,↓reduceIte,valBind,resultEq,x.1,size]
      split <;> simp [y.1] <;> omega
    | _ => simp [tableCount,sharedScan]

end Param.IdleTest
