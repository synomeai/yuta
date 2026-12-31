import Yuta.Kernel.Sharing

namespace Yuta.Term

mutual
/-- Test each index at its binding depth. -/
def testVars (p : Nat → Nat → Bool) (d : Nat) : Expr → Bool
  | .var i => p d i
  | .global _ | .univ _ => true
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => testVars p d a && testVars p (d+1) t
  | .app f x => testVars p d f && testVars p d x
  | .pack a x y => testVars p d a && testVars p d x && testVars p d y
  | .split x m t => testVars p d x && testVars p (d+1) m && testVars p (d+2) t
  | .fam _ xs | .intro _ _ xs => testList p d xs
  | .elim _ _ m bs x => testVars p d m && testList p d bs && testVars p d x
def testList (p : Nat → Nat → Bool) (d : Nat) : List Expr → Bool
  | [] => true
  | x::xs => testVars p d x && testList p d xs
end

end Yuta.Term

namespace Yuta.Typing
open Yuta.Term

/-- `n` binders that nobody uses. -/
def idle : Nat → Expr → Bool
  | 0,_ => true
  | n+1,.lam _ _ _ t => lift 1 (subst [.univ 0] t) == t && idle n (subst [.univ 0] t)
  | _,_ => false

namespace IdleTest

def outside (k d i : Nat) : Bool := i < d || d+k ≤ i

/-- `k` binders already crossed, `n` still to match. -/
def scan (k : Nat) : Nat → Expr → Bool
  | 0,t => testVars (outside k) 0 t
  | n+1,.lam _ _ a t => testVars (outside k) 0 a && scan (k+1) n t
  | _,_ => false

open Yuta.Metatheory (replace shift)

private theorem empty (t : Expr) (d : Nat) : testVars (outside 0) d t = true := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d, testList (outside 0) d xs = true)
      generalizing d with
  | var i => simp [testVars,outside]; omega
  | _ => simp_all [testVars,testList]

/-- Remove the outermost of the forbidden indices. The round trip checks
that index, and the smaller interval checks all the others. -/
private theorem remove (k d : Nat) (t : Expr) :
    testVars (outside (k+1)) d t = true ↔
    mapVars (shift 1) (d+k) (mapVars (replace [.univ 0]) (d+k) t) = t ∧
    testVars (outside k) d (mapVars (replace [.univ 0]) (d+k) t) = true := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      testList (outside (k+1)) d xs = true ↔
      (xs.map (mapVars (replace [.univ 0]) (d+k))).map (mapVars (shift 1) (d+k)) = xs ∧
      testList (outside k) d (xs.map (mapVars (replace [.univ 0]) (d+k))) = true)
      generalizing d with
  | var i =>
    by_cases h : i < d+k
    · simp [mapVars,h,testVars,outside]; omega
    cases e : i - (d+k) with
    | zero => simp [mapVars,h,e,replace,lift,testVars,outside]; omega
    | succ j =>
      have g : ¬ j + (d+k) < d+k := by omega
      simp [mapVars,h,e,replace,shift,g,testVars,outside] <;> omega
  | _ => simp [testVars,testList,mapVars, *,Nat.add_right_comm _ k,-List.map_map] <;>
      first | exact and_and_and_comm | simp only [and_assoc,and_left_comm,and_comm]

private theorem peel (n k : Nat) (t : Expr) :
    scan (k+1) n t = true ↔
    mapVars (shift 1) k (mapVars (replace [.univ 0]) k t) = t ∧
    scan k n (mapVars (replace [.univ 0]) k t) = true := by
  induction n generalizing k t with
  | zero => simpa [scan] using remove k 0 t
  | succ n ih =>
    cases t with
    | var i =>
      by_cases h : i < k
      · simp [mapVars,h,scan]
      cases e : i-k <;> simp [mapVars,replace,lift,h,e,scan]
    | _ => simp [scan,mapVars,remove,ih] <;>
      first | exact and_and_and_comm | simp only [and_assoc,and_left_comm,and_comm]

theorem scan_eq (n t) : idle n t = scan 0 n t := by
  induction n generalizing t with
  | zero => simp [idle,scan,empty]
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    cases t <;> simp only [idle,scan,empty,Bool.true_and,Bool.and_eq_true,beq_iff_eq,ih,peel] <;> rfl

/-- The least free index, capped at the total number of parameters.
The answer can be reused across annotations with different cutoffs. -/
def least (cap d : Nat) : Expr → Nat
  | .var i => if i < d then cap else min cap (i-d)
  | .global _ | .univ _ => cap
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => min (least cap d a) (least cap (d+1) t)
  | .app f x => min (least cap d f) (least cap d x)
  | .pack a x y => min (min (least cap d a) (least cap d x)) (least cap d y)
  | .split x m t => min (min (least cap d x) (least cap (d+1) m)) (least cap (d+2) t)
  | .fam _ xs | .intro _ _ xs => (xs.map (least cap d)).foldr min cap
  | .elim _ _ m bs x => min (min (least cap d m) ((bs.map (least cap d)).foldr min cap)) (least cap d x)

theorem least_ok (cap k d t) (h : k ≤ cap) :
    k ≤ least cap d t ↔ testVars (outside k) d t = true := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      k ≤ (xs.map (least cap d)).foldr min cap ↔ testList (outside k) d xs = true)
      generalizing d with
  | var i => simp [least,testVars,outside]; split <;> omega
  | _ =>
    have le : ∀ a b : Nat, k ≤ min a b ↔ k ≤ a ∧ k ≤ b := by intros; omega
    simp [least,testVars,testList,and_assoc, *]

open Yuta.Term.Shared

abbrev Cache (cap : Nat) :=
  Table (β := fun _ : Request => Nat) (fun q => least cap q.1 q.2)

@[inline] def certify {cap v : Nat} (work : StateM (Cache cap) Nat) (h : value work = v) :
    StateM (Cache cap) (Result v) := fun s =>
  let r := work s
  (⟨r.1,by change (work s).1 = _; rw [Subsingleton.elim s default]; exact h⟩,r.2)

/- Borrow the parent while expanding it, so the children's ownership
is visible. Request at least every sixth level, even
on paths alternating shared applications and exclusive nodes. -/
mutual
def minimum (cap : Nat) : Nat → (d : Nat) → (t : @& Expr) →
    StateM (Cache cap) (Result (least cap d t))
  | 0,d,t => pure ⟨least cap d t,rfl⟩
  | fuel+1,d,t =>
    if t matches .var _ | .global _ | .univ _ then pure ⟨least cap d t,rfl⟩ else
    withIsExclusive t (fun exclusive =>
      if (exclusive || (t matches .app ..)) && fuel % 6 != 0 then expandMin cap fuel d t
      else memo (f := fun q : Request => least cap q.1 q.2) t d (d,t) requestEq
        (expandMin cap fuel d t))
      (by funext; apply Prod.ext <;> exact Subsingleton.elim ..)

def expandMin (cap fuel d : Nat) (t : @& Expr) :
    StateM (Cache cap) (Result (least cap d t)) :=
  certify (do
    match t with
    | .var i => return if i < d then cap else min cap (i-d)
    | .global _ | .univ _ => return cap
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t =>
      return min (← minimum cap fuel d a).val (← minimum cap fuel (d+1) t).val
    | .app f x => return min (← minimum cap fuel d f).val (← minimum cap fuel d x).val
    | .pack a x y =>
      return min (min (← minimum cap fuel d a).val (← minimum cap fuel d x).val) (← minimum cap fuel d y).val
    | .split x m t =>
      return min (min (← minimum cap fuel d x).val (← minimum cap fuel (d+1) m).val)
        (← minimum cap fuel (d+2) t).val
    | .fam _ xs | .intro _ _ xs => return (← xs.mapM fun x => Subtype.val <$> minimum cap fuel d x).foldr min cap
    | .elim _ _ m bs x =>
      return min (min (← minimum cap fuel d m).val
        ((← bs.mapM fun b => Subtype.val <$> minimum cap fuel d b).foldr min cap)) (← minimum cap fuel d x).val)
    (by cases t <;> simp only [least,valBind,valPure,valMap,valList,resultEq])
end

def sharedScan (cap k : Nat) : Nat → Expr → StateM (Cache cap) Bool
  | 0,t => do return k ≤ (← minimum cap Yuta.Term.Shared.traversalBudget 0 t).val
  | n+1,.lam _ _ a t => do
    if k = 0 then return ← sharedScan cap (k+1) n t
    if k > (← minimum cap Yuta.Term.Shared.traversalBudget 0 a).val then return false
    sharedScan cap (k+1) n t
  | _,_ => pure false

theorem sharedScan_eq (cap k n t) (h : k+n ≤ cap) : value (sharedScan cap k n t) = scan k n t := by
  induction n generalizing k t with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [sharedScan,valBind,valPure,resultEq,decide_eq_true_eq,scan]
    exact least_ok _ _ _ _ h
  | succ n ih =>
    cases t with
    | lam _ _ a t =>
      have e := ih (k+1) t (by omega)
      have l := least_ok cap k 0 a (by omega)
      by_cases z : k = 0
      · subst k; simp [sharedScan,scan,empty,e]
      simp only [sharedScan,z,↓reduceIte,valBind,resultEq,scan]
      split <;> simp [e] <;> grind
    | _ => simp [sharedScan,scan]

mutual
def size : Expr → Nat
  | .var _ | .global _ | .univ _ => 1
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => 1 + size a + size t
  | .pack a x y | .split a x y => 1 + size a + size x + size y
  | .fam _ xs | .intro _ _ xs => 1 + listSize xs
  | .elim _ _ m bs x => 1 + size m + listSize bs + size x
def listSize : List Expr → Nat
  | [] => 1
  | x::xs => 1 + size x + listSize xs
end

/-- The remaining budget is kept even on a short-circuit failure. -/
inductive Step where
  | exhausted
  | done (left : Nat) (answer : Bool)

@[inline] def node (b : Nat) (f : Nat → Step) : Step :=
  if b = 0 then .exhausted else f (b-1)

@[inline] def more (x : Step) (f : Nat → Step) : Step :=
  match x with
  | .done r true => f r
  | _ => x

mutual
def visit (p : @& (Nat → Nat → Bool)) (d b : Nat) (t : @& Expr) : Step :=
  node b fun r =>
    match t with
    | .var i => .done r (p d i)
    | .global _ | .univ _ => .done r true
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t =>
      more (visit p d r a) fun s => visit p (d+1) s t
    | .app f x => more (visit p d r f) fun s => visit p d s x
    | .pack a x y => more (visit p d r a) fun s =>
      more (visit p d s x) fun u => visit p d u y
    | .split x m t => more (visit p d r x) fun s =>
      more (visit p (d+1) s m) fun u => visit p (d+2) u t
    | .fam _ xs | .intro _ _ xs => visitList p d r xs
    | .elim _ _ m bs x => more (visit p d r m) fun s =>
      more (visitList p d s bs) fun u => visit p d u x
def visitList (p : @& (Nat → Nat → Bool)) (d b : Nat) (xs : @& List Expr) : Step :=
  node b fun r =>
    match xs with
    | [] => .done r true
    | x::xs => more (visit p d r x) fun s => visitList p d s xs
end

def tree (k : Nat) : Nat → Nat → Expr → Step
  | 0,b,t => if k = 0 then .done b true else visit (outside k) 0 b t
  | n+1,b,t => node b fun r =>
    match t with
    | .lam _ _ a u =>
      if k = 0 then tree (k+1) n r u
      else more (visit (outside k) 0 r a) fun s => tree (k+1) n s u
    | _ => .done r false

/-- With budget b and size s, exhaustion requires s > b. Otherwise
the answer is exact and the number of steps is b minus the remainder. -/
def Valid (b s : Nat) (v : Bool) : Step → Prop
  | .exhausted => b < s
  | .done r w => r ≤ b ∧ b ≤ r+s ∧ w = v

private theorem validNode {b s v f} (h : ∀ r, Valid r s v (f r)) :
    Valid b (1+s) v (node b f) := by
  unfold node
  split
  · simp [Valid, *]; omega
  have a := h (b-1)
  cases e : f (b-1) <;> rw [e] at a <;> simp only [Valid] at * <;> grind

private theorem validMore {b s t v w x f} (h : Valid b s v x) (g : ∀ r, Valid r t w (f r)) :
    Valid b (s+t) (v && w) (more x f) := by
  cases x with
  | exhausted => simp [Valid,more] at *; omega
  | done r u =>
    cases u
    · simp [Valid,more] at *; grind
    have a := g r
    cases e : f r <;> rw [e] at a <;> simp only [Valid,more,e] at * <;> grind

private theorem validDone {b s v} : Valid b s v (.done b v) := by simp [Valid]

theorem visit_ok (p d b t) : Valid b (size t) (testVars p d t) (visit p d b t) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d b,
      Valid b (listSize xs) (testList p d xs) (visitList p d b xs)) generalizing d b <;>
    (first | rw [visit] | rw [visitList]) <;>
    simp only [size,listSize,testVars,testList,Nat.add_assoc,Bool.and_assoc] <;>
    first
    | exact validNode (s := 0) fun _ => validDone
    | (apply validNode; intro r; repeat' first | apply validMore | intro z | solve_by_elim)

theorem tree_ok (k n b t) : Valid b (size t) (scan k n t) (tree k n b t) := by
  induction n generalizing k b t with
  | zero =>
    rw [tree,scan]
    split
    · subst k; rw [empty]; exact validDone
    · exact visit_ok ..
  | succ n ih =>
    cases t with
    | lam _ _ a t =>
      rw [tree,scan,size,Nat.add_assoc]
      apply validNode
      intro r
      by_cases h : k = 0
      · subst k
        simp only [empty,Bool.true_and,↓reduceIte]
        exact validMore (s := size a) (v := true) (x := .done r true)
          (f := fun s => tree 1 n s t) validDone (fun s => ih 1 s t)
      · simp only [h,↓reduceIte]
        exact validMore (visit_ok ..) (fun s => ih _ s _)
    | _ =>
      rw [tree]; simp only [scan,size,Nat.add_assoc]
      first | exact validNode (s := 0) fun _ => validDone | exact validNode fun _ => validDone

def budget : Nat := 4096

def run (b n : Nat) (t : Expr) : Bool :=
  match tree 0 n b t with
  | .done _ v => v
  | .exhausted => value (sharedScan n 0 n t)

theorem run_eq (b n t) : run b n t = idle n t := by
  have h := tree_ok 0 n b t
  rw [scan_eq]
  unfold run
  cases e : tree 0 n b t with
  | exhausted => exact sharedScan_eq _ _ _ _ (by omega)
  | done => rw [e] at h; exact h.2.2

/-- The hot loop drops the remainder on failure. Zero means false,
one means exhausted, and r+2 means success with r steps left. -/
def encode : Step → Nat
  | .exhausted => 1
  | .done r true => r+2
  | .done _ false => 0

@[inline] private def next (x : Nat) (f : Nat → Nat) := if x < 2 then x else f x

mutual
def fastVisit (k d b : Nat) (t : @& Expr) : Nat :=
  if b ≤ 2 then 1 else
    let r := b-1
    match t with
    | .var i => if outside k d i then r else 0
    | .global _ | .univ _ => r
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t =>
      next (fastVisit k d r a) fun s => fastVisit k (d+1) s t
    | .app f x => next (fastVisit k d r f) fun s => fastVisit k d s x
    | .pack a x y => next (fastVisit k d r a) fun s =>
      next (fastVisit k d s x) fun u => fastVisit k d u y
    | .split x m t => next (fastVisit k d r x) fun s =>
      next (fastVisit k (d+1) s m) fun u => fastVisit k (d+2) u t
    | .fam _ xs | .intro _ _ xs => fastList k d r xs
    | .elim _ _ m bs x => next (fastVisit k d r m) fun s =>
      next (fastList k d s bs) fun u => fastVisit k d u x
def fastList (k d b : Nat) (xs : @& List Expr) : Nat :=
  if b ≤ 2 then 1 else
    match xs with
    | [] => b-1
    | x::xs => next (fastVisit k d (b-1) x) fun s => fastList k d s xs
end

private theorem next_eq {x y f g} (h : x = encode y)
    (a : ∀ r, f (r+2) = encode (g r)) : next x f = encode (more y g) := by
  subst x
  cases y with
  | exhausted => rfl
  | done r v => cases v <;> simp [encode,next,more,a,show ¬ r+2 < 2 by omega]

theorem fastVisit_eq (k d b t) : fastVisit k d (b+2) t = encode (visit (outside k) d b t) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d b,
      fastList k d (b+2) xs = encode (visitList (outside k) d b xs)) generalizing d b <;>
    (first | rw [fastVisit,visit] | rw [fastList,visitList]) <;>
    (first | cases b | (rename_i d b; cases b)) <;>
    simp only [node,show ∀ r : Nat, ¬ r.succ+2 ≤ 2 by intros; omega, Nat.succ_sub_one,
      Nat.le_refl,Nat.succ_ne_zero,↓reduceIte] <;>
    first
    | rfl
    | (split <;> simp_all only [encode])
    | (repeat' first | apply next_eq | intro z | solve_by_elim)

def fastTree (k : Nat) : Nat → Nat → Expr → Nat
  | 0,b,t => if k = 0 then b else fastVisit k 0 b t
  | n+1,b,t => if b ≤ 2 then 1 else
    match t with
    | .lam _ _ a u =>
      if k = 0 then fastTree (k+1) n (b-1) u
      else next (fastVisit k 0 (b-1) a) fun s => fastTree (k+1) n s u
    | _ => 0

theorem fastTree_eq (k n b t) : fastTree k n (b+2) t = encode (tree k n b t) := by
  induction n generalizing k b t with
  | zero => rw [fastTree,tree]; split <;> first | rfl | exact fastVisit_eq ..
  | succ n ih =>
    simp only [fastTree,tree]
    cases b with
    | zero => rfl
    | succ r =>
      cases t <;> try rfl
      simp only [node,Nat.succ_sub_one,show ¬ r.succ+2 ≤ 2 by omega,
        Nat.succ_ne_zero,↓reduceIte]
      split
      · exact ih ..
      · exact next_eq (fastVisit_eq ..) (fun s => ih _ s _)

def fastRun (b n : Nat) (t : Expr) : Bool :=
  let r := fastTree 0 n (b+2) t
  if r = 1 then value (sharedScan n 0 n t) else r != 0

@[csimp] theorem fastRun_eq : @run = @fastRun := by
  funext b n t
  unfold run fastRun
  rw [fastTree_eq]
  cases tree 0 n b t with
  | exhausted => rfl
  | done r v => cases v <;> simp [encode]

/-- Sample a bounded number of sibling pairs after the short pass.
An address match is only a hint to skip the longer tree pass. -/
def children : Expr → Option (Expr × Expr)
  | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t | .app a t
  | .pack _ a t | .split _ a t | .elim _ _ a _ t
  | .fam _ (a::t::_) | .intro _ _ (a::t::_) => some (a,t)
  | _ => none

def pairs : Nat → Expr → List (Expr × Expr)
  | 0,_ => []
  | h+1,t => match children t with
    | none => []
    | some (x,y) => (x,y) :: (pairs h x ++ pairs h y)

def sample {v : Bool} (go : Bool → Result v) : List (Expr × Expr) → Result v
  | [] => go false
  | (x,y)::ps =>
    withPtrAddr x (fun a => withPtrAddr y (fun b =>
      if a == b && (children x).isSome then go true else sample go ps) (fun _ _ => Subsingleton.elim ..))
      (fun _ _ => Subsingleton.elim ..)

def resume (n : Nat) (t : Expr) (shared : Bool) : Result (idle n t) :=
  if shared then
    ⟨value (sharedScan n 0 n t),by rw [sharedScan_eq _ _ _ _ (by omega),scan_eq]⟩
  else ⟨run Yuta.Term.Shared.traversalBudget n t,run_eq ..⟩

def adaptive (n : Nat) (t : Expr) : Bool :=
  let r := fastTree 0 n (budget+2) t
  if r = 1 then (sample (resume n t) (pairs 8 t)).val else r != 0

theorem adaptive_eq (n t) : adaptive n t = idle n t := by
  unfold adaptive
  have h := run_eq budget n t
  rw [fastRun_eq] at h
  unfold fastRun at h
  dsimp only at *
  split
  · exact resultEq _
  · split at h <;> first | contradiction | exact h

end IdleTest

def idleFast := IdleTest.adaptive

@[csimp] theorem idle_eq : @idle = @idleFast := by
  funext n t; exact (IdleTest.adaptive_eq n t).symm

end Yuta.Typing
