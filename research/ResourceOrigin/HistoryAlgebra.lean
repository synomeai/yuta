import Yuta.Ownership.Ownership
import research.History
import research.ResourceOrigin.Six
/-! Single-address ownership observations. The frame does not act.
A borrow tests local possession without changing the heap. A probe compares
a tag. Only the probe takes a caller-supplied tag. -/
namespace Yuta.HistoryAlgebra
open Research.Ownership Yuta.Foundation
inductive Slot where
 | vacant (g : Nat)
 | held (g : Nat)
 | blocked
inductive Op where
 | issue | release | borrow | probe (g : Nat)
def next (inc : Nat → Nat) : Slot → Op → Option Slot
 | .vacant g, .issue => some (.held g)
 | .held g, .release => some (.vacant (inc g))
 | .held g, .borrow => some (.held g)
 | .held g, .probe k => if g = k then some (.held g) else none
 | _,_ => none
def run (inc : Nat → Nat) := History.ask (fun _ => ()) (next inc)
theorem exactView (inc : Nat → Nat) (s t : Slot) :
    (∀ xs, run inc s xs = run inc t xs) ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have a := h [.issue]
  have b := h [.borrow]
  have c := fun g => h [.probe g]
  have d := fun g => h [.issue,.probe g]
  cases s <;> cases t <;> simp [run,History.ask,next] at a b ⊢
  · rename_i g k; have z := d g; by_cases e : k = g
    · exact e.symm
    · simp [run,History.ask,next,e] at z
  · rename_i g k; have z := c g; by_cases e : k = g
    · exact e.symm
    · simp [run,History.ask,next,e] at z

abbrev Machine := Heap × Rights
def slot (p : Addr) (tag : Nat → Nat) (x : Machine) : Slot :=
  if (x.1 p).value.isSome then
    match x.2 p with
    | none => .blocked
    | some g => .held (tag g)
  else .vacant (tag (x.1 p).gen)
def exec (p : Addr) (tag : Nat → Nat) (x : Machine) : Op → Option Machine
 | .issue => alloc x.1 x.2 p 0
 | .release => (x.2 p).map fun _ => (free x.1 p, put x.2 p none)
 | .borrow => (x.2 p).map fun _ => x
 | .probe k => (x.2 p).bind fun g => if tag g = k then some x else none
variable (p : Addr) (tag inc : Nat → Nat) (comm : ∀ n, tag (n+1) = inc (tag n))
theorem safe {x y : Machine} {f : Rights} (v : Valid x.1 x.2 f) (o : Op)
    (h : exec p tag x o = some y) : Valid y.1 y.2 f := by
  cases o with
  | issue => exact (allocValid v h).1
  | release =>
    obtain ⟨g,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact release v e
  | borrow =>
    obtain ⟨g,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact v
  | probe k =>
    obtain ⟨g,e,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> simp_all
include comm in
theorem sim {x : Machine} {f : Rights} (v : Valid x.1 x.2 f) (o : Op) :
    (exec p tag x o).map (slot p tag) = next inc (slot p tag x) o := by
  cases e : x.2 p with
  | none =>
    cases a : (x.1 p).value <;> cases o <;> simp [exec,slot,alloc,next,e,a,put]
  | some g =>
    obtain ⟨a,w,b⟩ := current v e
    cases o <;> simp [exec,slot,alloc,next,e,a,b,put,free,comm] <;> split <;> simp_all [slot]

include comm in
theorem agree {x : Machine} {f : Rights} (v : Valid x.1 x.2 f) (xs : List Op) :
    History.ask (fun _ => ()) (exec p tag) x xs = run inc (slot p tag x) xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons o os ih =>
    unfold run
    rw [History.ask,History.ask,← sim p tag inc comm v o, Option.bind_map]
    cases e : exec p tag x o with
    | none => rfl
    | some y => exact ih (safe p tag v o e)

include comm in
theorem physical {x y : Machine} {f g : Rights} (v : Valid x.1 x.2 f) (w : Valid y.1 y.2 g) :
    save (History.model (fun _ => ()) (exec p tag)) x =
    save (History.model (fun _ => ()) (exec p tag)) y ↔ slot p tag x = slot p tag y := by
  rw [History.test,← exactView inc]
  simp only [agree p tag inc comm v,agree p tag inc comm w]
#print axioms physical
def held (g : Nat) : Machine := (fun _ => ⟨g,some 0⟩,fun _ => some g)
theorem heldValid (g : Nat) : Valid (held g).1 (held g).2 noneHeld :=
  fun _ => .inr ⟨rfl,rfl⟩
def renew (k : Nat) : List Op := [.release,.issue,.probe k]
theorem observed (g k : Nat) : History.ask (fun _ => ()) (exec p tag) (held g) (renew k) =
    if tag (g+1) = k then some () else none := by
  simp [History.ask,renew,exec,held,free,alloc,put]; split <;> rfl
theorem necessary (h : ∀ x y : Machine, Valid x.1 x.2 noneHeld → Valid y.1 y.2 noneHeld →
    slot p tag x = slot p tag y → ∀ xs, History.ask (fun _ => ()) (exec p tag) x xs =
      History.ask (fun _ => ()) (exec p tag) y xs) {m n : Nat} (e : tag m = tag n) :
    tag (m+1) = tag (n+1) := by
  have a := h _ _ (heldValid m) (heldValid n) (by simp [slot,held,e]) (renew (tag (n+1)))
  rw [observed,observed] at a
  split at a <;> simp_all
theorem wrap : History.ask (fun _ => ()) (exec p (· % 2)) (held 0)
    [.release,.issue,.release,.issue,.probe 0] = some () ∧
    History.ask (fun _ => ()) (exec p id) (held 0)
    [.release,.issue,.release,.issue,.probe 0] = none := by
  simp [History.ask,exec,held,free,alloc,put]
open Yuta.Origin YutaUsage
def debit : Op → List Bool
  | .borrow => [true]
  | _ => []
def count (xs : List Op) := measure (xs.flatMap debit)
theorem sameHeapDifferentUse (g : Nat) :
    exec p tag (held g) .borrow = some (held g) ∧
    Fits .linear (count [.borrow]) ∧ ¬ Fits .linear (count [.borrow,.borrow]) := by
  exact ⟨rfl,by decide,by decide⟩
def jointView (z : Machine × D) (b : Grant) (d : D) :=
    Fits b (z.2 + d)
include comm in
theorem joint {x y : Machine} {f g : Rights} (v : Valid x.1 x.2 f) (w : Valid y.1 y.2 g)
    (u r : D) :
    ((∀ b d, jointView (x,u) b d ↔ jointView (y,r) b d) ∧
     ∀ xs, History.ask (fun _ => ()) (exec p tag) x xs =
            History.ask (fun _ => ()) (exec p tag) y xs) ↔
     (u,slot p tag x) = (r,slot p tag y) := by
  rw [←History.test,physical p tag inc comm v w,Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro a; apply (preciseAll _ _).mp
    intro b; simpa [jointView,Rig.az] using a b 0
  · rintro rfl b d; rfl
#print axioms necessary
#print axioms wrap
#print axioms sameHeapDifferentUse
#print axioms joint
theorem noReplay :
    (∀ old now : Nat, old < now → exec p tag (held now) (.probe (tag old)) = none) ↔
      Function.Injective tag := by
  have probe (old now : Nat) : exec p tag (held now) (.probe (tag old)) = none ↔
      tag now ≠ tag old := by simp [exec,held]
  simp only [probe]
  constructor
  · intro h a b e
    rcases Nat.lt_trichotomy a b with l|l|l
    · exact False.elim (h a b l e.symm)
    · exact l
    · exact False.elim (h b a l e)
  · intro h a b l eq
    exact Nat.ne_of_lt l (h eq.symm)

theorem compressionFails :
    (measure [false,true]).get 0 = (measure [true,true]).get 0 ∧
    Fits .mixed (measure [false,true]) ∧ ¬Fits .mixed (measure [true,true]) := by decide

theorem coarse {x y : Machine} {f g : Rights} (v : Valid x.1 x.2 f) (w : Valid y.1 y.2 g) :
    (∀ xs, History.ask (fun _ => ()) (exec p (fun _ => 0)) x xs =
            History.ask (fun _ => ()) (exec p (fun _ => 0)) y xs) ↔
    slot p (fun _ => 0) x = slot p (fun _ => 0) y := by
  rw [← History.test,physical p _ id (fun _ => rfl) v w]
#print axioms noReplay
#print axioms compressionFails
#print axioms coarse
def accepts (x : Machine) (u : D) (xs : List Op) (b : Grant) :=
  History.ask (fun _ => ()) (exec p tag) x xs = some () ∧ Fits b (u + count xs)

include comm in
theorem shared {x y : Machine} {f g : Rights} (v : Valid x.1 x.2 f) (w : Valid y.1 y.2 g)
    (u r : D) :
    (∀ xs b, accepts p tag x u xs b ↔ accepts p tag y r xs b) ↔
    (u,slot p tag x) = (r,slot p tag y) := by
  rw [← joint p tag inc comm v w]
  constructor
  · intro h
    have e : u = r := by
      apply (preciseAll _ _).mp
      intro b
      simpa [accepts, History.ask,count,Yuta.Origin.measure,Rig.az] using h [] b
    subst r
    refine ⟨fun _ _ => Iff.rfl,fun xs => ?_⟩
    have allFit (d : D) : Fits .reuse d := by
      rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    apply Option.ext
    rintro ⟨⟩
    simpa [accepts,allFit] using h xs .reuse
  · rintro ⟨a,b⟩ xs k
    unfold accepts
    rw [b xs]
    exact and_congr Iff.rfl (a k (count xs))
#print axioms shared
/-! Open histories count uses of the hole. Fixed actions affect ownership,
but do not charge that variable. Hiding preserves logical occurrences only.
The earlier example 'count' charges concrete borrow operations instead. -/
inductive H where
 | hole | act (o : Op) | hide (x : H) | seq (x y : H)
open H
def paths : H → Paths
 | hole => [true]
 | act _ => []
 | hide x => (paths x).map (fun _ => false)
 | seq x y => paths x ++ paths y
def sub (y : H) : H → H
 | hole => y
 | act o => act o
 | hide x => hide (sub y x)
 | seq x z => seq (sub y x) (sub y z)
theorem projected (x y : H) : paths (sub y x) = plug (paths x) (paths y) := by
  induction x with
  | hole => simp [sub,paths,plug]
  | act => rfl
  | seq a b i j => simp [sub,paths,i,j,plug,List.flatMap_append]
  | hide x i =>
    simp only [sub,paths,i,plug]
    induction paths x with
    | nil => rfl
    | cons b bs ih => simp [List.map_append,List.map_map,Function.comp_def,ih]
def bill (x : H) := Yuta.Origin.measure (paths x)
def ops (a : List Op) : H → List Op
 | hole => a
 | act o => [o]
 | hide _ => []
 | seq x y => ops a x ++ ops a y
def effect {S : Type} (step : S → Op → Option S) (a : S → Option S) : H → S → Option S
 | hole => a
 | act o => fun s => step s o
 | hide _ => some
 | seq x y => fun s => (effect step a x s).bind (effect step a y)
variable {S : Type} (step : S → Op → Option S) (a : S → Option S)
theorem add (x y : H) :
    bill (seq x y) = bill x + bill y ∧
    effect step a (seq x y) = fun s => (effect step a x s).bind (effect step a y) :=
  ⟨appendD _ _,rfl⟩
theorem mul (x y : H) :
    bill (sub y x) = bill x * bill y ∧
    effect step a (sub y x) = effect step (effect step a y) x := by
  refine ⟨by unfold bill; rw [projected,plugD],?_⟩
  induction x <;> simp_all [sub,effect]
def replay (w : List Op) (s : S) := History.ask id step s w
theorem concrete (x : H) (w : List Op) :
    effect step (replay step w) x = replay step (ops w x) := by
  induction x with
  | hole | hide => rfl
  | act o => funext s; simp [effect,ops,replay,History.ask]
  | seq x y i j =>
    funext s
    simp only [ops,effect,i,j,replay]
    induction ops w x generalizing s with
    | nil => rfl
    | cons o os ih => simp [History.ask,Option.bind_assoc,ih]
#print axioms mul
#print axioms concrete

theorem bridge {x : Machine} {f : Rights} (v : Valid x.1 x.2 f) (t : H) (w : List Op) :
    (effect (exec p (fun _ => 0)) (replay (exec p (fun _ => 0)) w) t x).map
      (slot p (fun _ => 0)) =
    effect (next id) (replay (next id) w) t (slot p (fun _ => 0) x) := by
  rw [concrete,concrete]
  unfold replay
  induction ops w t generalizing x with
  | nil => rfl
  | cons o os ih =>
    rw [History.ask,History.ask,← sim p (fun _ => 0) id (fun _ => rfl) v o,Option.bind_map]
    cases e : exec p (fun _ => 0) x o with
    | none => rfl
    | some y => exact ih (safe p _ v o e)

def view (x : D) := x.get 1 ≠ 0
def complete {Z : Type} (r : D → Z) :=
  ∀ x y, (view x ↔ view y) → r x = r y → x = y

theorem injective {Z : Type} (r : D → Z) (ok : complete r)
    (combine : Z → Z → Z) (law : ∀ x y, r (x+y) = combine (r x) (r y)) :
    Function.Injective r := by
  have live (x : D) : view (x+1) := by
    unfold view; rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have see (x : D) : view x ↔ (x+1).get 1 = .many := by
    unfold view; rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro x y e
  have k : x+1 = y+1 :=
    ok _ _ (iff_of_true (live x) (live y)) (by rw [law,law,e])
  exact ok _ _ (by rw [see,see,k]) e

theorem noThree (r : D → Fin 3) (ok : complete r) :
    ¬ ∃ combine : Fin 3 → Fin 3 → Fin 3, ∀ x y : D, r (x+y) = combine (r x) (r y) := by
  rintro ⟨c,h⟩
  have inj := injective r ok c h
  have diff (x y : D) (n : x.get 0 ≠ y.get 0 ∨ x.get 1 ≠ y.get 1) : r x ≠ r y := by
    intro a; have := inj a; subst y; simp at n
  have a := diff 0 1 (by decide)
  have b := diff 0 mixed (by decide)
  have d := diff 0 top (by decide)
  have e := diff 1 mixed (by decide)
  have f := diff 1 top (by decide)
  have g := diff mixed top (by decide)
  omega
def borrow := fun s => next id s .borrow
theorem notSub :
    bill hole = bill (seq (act .borrow) hole) ∧
    effect (next id) borrow hole = effect (next id) borrow (seq (act .borrow) hole) ∧
    effect (next id) borrow (sub (act .issue) hole) (.vacant 0) = some (.held 0) ∧
    effect (next id) borrow (sub (act .issue) (seq (act .borrow) hole)) (.vacant 0) = none := by
  refine ⟨rfl,?_,rfl,rfl⟩
  funext s; cases s <;> rfl
#print axioms bridge
#print axioms noThree
#print axioms injective
#print axioms notSub

inductive E where
 | unit | dead | arrow (src dst : Bool)
 deriving DecidableEq
open E
def thenE : E → E → E
 | unit,x => x
 | x,unit => x
 | arrow a b, arrow c d => if b == c then arrow a d else dead
 | _,_ => dead
def cell (b : Bool) : Slot := if b then .held 0 else .vacant 0
def denote : E → Slot → Option Slot
 | unit,s => some s
 | dead,_ => none
 | arrow a b,.held _ => if a then some (cell b) else none
 | arrow a b,.vacant _ => if a then none else some (cell b)
 | arrow ..,.blocked => none
theorem compose (i j : E) (s : Slot) :
    denote (thenE i j) s = (denote i s).bind (denote j) := by
  cases i <;> cases j <;> cases s <;> repeat' first | rfl | cases ‹Bool›
def atom : Op → E
 | .issue => arrow false true
 | .release => arrow true false
 | .borrow => arrow true true
 | .probe k => if 0 = k then arrow true true else dead
def summarize (a : E) : H → E
 | hole => a
 | act o => atom o
 | hide _ => unit
 | seq x y => thenE (summarize a x) (summarize a y)
theorem finite (a : E) (x : H) :
    effect (fun s o => next (fun _ => 0) (match s with | .held _ => .held 0 | .vacant _ => .vacant 0 | .blocked => .blocked) o) (denote a) x = denote (summarize a x) := by
  induction x with
  | hole | hide => rfl
  | seq x y i j => funext s; rw [effect,summarize,compose,i,j]
  | act o =>
    funext s
    cases o with
    | probe k => by_cases h : 0 = k <;> cases s <;> simp [effect,summarize,atom,next,denote,cell,h]
    | _ => cases s <;> rfl
theorem allE (i : E) : ∃ x, ∀ a, summarize a x = i := by
  cases i with
  | unit => exact ⟨hide hole,fun _ => rfl⟩
  | dead => exact ⟨seq (act .issue) (act .issue),fun _ => rfl⟩
  | arrow b c =>
    cases b <;> cases c
    · exact ⟨seq (act .issue) (act .release),fun _ => rfl⟩
    · exact ⟨act .issue,fun _ => rfl⟩
    · exact ⟨act .release,fun _ => rfl⟩
    · exact ⟨act .borrow,fun _ => rfl⟩
theorem distinguish (i j : E)
    (h : ∀ s, denote i (cell s) = denote j (cell s)) : i = j := by
  have a := h true
  have b := h false
  clear h
  cases i <;> cases j <;> simp [cell,denote] at a b ⊢
  all_goals
    try (rename_i x y z w; cases x <;> cases y <;> cases z <;> cases w <;> simp at a b ⊢)
    try (rename_i x y; cases x <;> cases y <;> simp at a b ⊢)
theorem table (i : E) (x y : H) :
    summarize i (sub y x) = summarize (summarize i y) x := by
  induction x <;> simp_all [sub,summarize]
#print axioms finite
#print axioms distinguish
#print axioms table
def five (x : D) : Fin 5 :=
  match x.get 0,x.get 1 with
  | .none,_ => 0
  | .once,.none => 1
  | .once,_ => 2
  | .many,.once => 3
  | _,_ => 4
def back : Fin 5 → D
 | 0 => 0 | 1 => e | 2 => 1 | 3 => mixed | 4 => g
theorem closed5 (x y : D) :
    five (x*y) = five (back (five x) * back (five y)) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD y with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
def decode (l : Bool) (k : Fin 5) := if l && k == 4 then top else back k
theorem recover5 (x : D) : decode (decide (x.get 1 ≠ 0)) (five x) = x := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Grade.ext <;> intro i <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
#print axioms closed5
#print axioms recover5

theorem min5 {Z : Type} (r : D → Z) (ok : complete r)
    (op : Z → Z → Z) (law : ∀ x y, r (x*y) = op (r x) (r y))
    {x y : D} (eq : r x = r y) : five x = five y := by
  have same (d : D) : r (x*d) = r (y*d) := by rw [law,law,eq]
  have hid (d : D) : ¬view (d*e) := by
    unfold view; rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have logical (d : D) : (d*e).get 0 = d.get 0 := by
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have l : x.get 0 = y.get 0 := by
    rw [← logical x,← logical y,ok _ _ (iff_of_false (hid x) (hid y)) (same e)]
  have ne : r mixed ≠ r top := by
    intro h
    have t := ok mixed top (by unfold view; decide) h
    exact (by decide : mixed.get 1 ≠ top.get 1) (congrArg (fun d : D => d.get 1) t)
  have once (d : D) : d.get 1 = 1 ↔ r (d*mixed) ≠ r (d*top) := by
    have ext (u v : D) (a : u.get 0 = v.get 0) (b : u.get 1 = v.get 1) : u = v := by
      apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
    have diff (u v : D) (a : u.get 0 = mixed.get 0) (b : u.get 1 = mixed.get 1)
        (c : v.get 0 = top.get 0) (f : v.get 1 = top.get 1) : r u ≠ r v := by
      rw [ext u mixed a b,ext v top c f]; exact ne
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact iff_of_true rfl (diff _ _ rfl rfl rfl rfl)
            | exact iff_of_false (by decide) (fun h => h (congrArg r (ext _ _ rfl rfl)))
  have m : x.get 1 = 1 ↔ y.get 1 = 1 := by rw [once,once,same,same]
  have key (d : D) : five d = (match d.get 0 with
      | .none => 0 | .once => if d.get 1 = 1 then 2 else 1
      | .many => if d.get 1 = 1 then 3 else 4) := by
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [key,key,l]
  simp only [m]
#print axioms min5

#print axioms allE
#print axioms compose
#print axioms add

/-! Exact finite quotient. A response is sampled at all six arguments.
The lists below are certificates of reachability, not a bound on word length.
All computation uses kernel reduction, with no native decision oracle. -/
namespace Census
abbrev Response := E × E × E × E × E × E
abbrev Key := Q × Q × Response
def response (t : H) : Response :=
  (summarize unit t, summarize dead t, summarize (arrow false false) t,
   summarize (arrow false true) t, summarize (arrow true false) t, summarize (arrow true true) t)
def key (t : H) : Key := ((bill t).get 0, (bill t).get 1, response t)

private def skip := hide (act .borrow)
-- Short words use I (issue), R (release), B (borrow) and X (hole).
private def I := act .issue
private def R := act .release
private def B := act .borrow
private def X := hole
private def word (w : List H) := w.foldr seq skip

/-- Representatives grouped by the number of visible holes, clipped at two. -/
private def zeroLive : List H := List.map word [
    [], [I], [R], [B], [I,I],
    [I,R]]
private def oneLive : List H := List.map word [
    [X], [X,I], [X,R], [X,B], [I,X],
    [R,X], [B,X], [X,I,I], [X,I,R], [I,X,I],
    [I,X,R], [I,X,B], [I,R,X], [R,X,I], [R,X,R],
    [R,X,B], [B,X,I], [B,X,R], [B,X,B], [I,X,I,R],
    [I,R,X,I], [I,R,X,R], [I,R,X,B], [R,X,I,R], [B,X,I,R],
    [I,R,X,I,R]]
private def manyLive : List H := List.map word [
    [X,X], [X,X,I], [X,X,R], [X,X,B], [X,I,X],
    [X,R,X], [I,X,X], [R,X,X], [X,X,I,X], [X,X,I,I],
    [X,X,I,R], [X,X,R,X], [X,I,X,I], [X,I,X,R], [X,R,X,I],
    [X,R,X,R], [X,R,X,B], [I,X,X,R], [I,X,I,X], [R,X,X,I],
    [R,X,R,X], [B,X,I,X], [I,X,I,X,I], [R,X,R,X,R]]
def reps : List H :=
  zeroLive ++ zeroLive.map (seq (hide hole)) ++ zeroLive.map (seq (hide (seq hole hole))) ++
  oneLive ++ oneLive.map (seq (hide hole)) ++ manyLive
def keys := reps.map key
def functions := (reps.map response).eraseDups
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem size : keys.length = 94 ∧ functions.length = 38 := by decide +kernel
local instance : DecidableEq Response := by unfold Response; infer_instance
theorem distinctKeys : keys.Nodup := by decide +kernel
theorem distinctFunctions : functions.Nodup := by decide +kernel

private def generators := [hole, hide hole, hide (seq hole hole), I, R, B, act (.probe 1)]
theorem closed : reps.all (fun t => generators.all (fun u => keys.contains (key (seq t u)))) = true := by
  decide +kernel

theorem response_eq (u v : H) : response u = response v ↔ ∀ i, summarize i u = summarize i v := by
  simp only [response,Prod.mk.injEq]
  constructor
  · rintro ⟨p,q,r,s,t,w⟩ (_|_|⟨(_|_),(_|_)⟩) <;> assumption
  · intro h; exact ⟨h _,h _,h _,h _,h _,h _⟩

theorem key_eq (u v : H) :
    key u = key v ↔ bill u = bill v ∧ ∀ i, summarize i u = summarize i v := by
  simp only [key,Prod.mk.injEq,response_eq]
  constructor
  · rintro ⟨l,r,h⟩
    refine ⟨?_,h⟩
    apply Grade.ext; intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
  · rintro ⟨e,h⟩; rw [e]; exact ⟨rfl,rfl,h⟩

theorem plusBill (u v : H) : bill (seq u v) = bill u + bill v := appendD _ _
theorem timesBill (u v : H) : bill (sub v u) = bill u * bill v := by
  unfold bill; rw [projected,plugD]
theorem erasedBill (u : H) : bill (hide u) = e * bill u := by
  have h := timesBill (hide hole) u
  change bill (hide u) = (e + 0) * bill u at h
  rwa [Rig.az] at h
theorem seqCongr {u v w z : H} (l : key u = key v) (r : key w = key z) :
    key (seq u w) = key (seq v z) := by
  obtain ⟨i,j⟩ := (key_eq _ _).mp l
  obtain ⟨k,m⟩ := (key_eq _ _).mp r
  apply (key_eq _ _).mpr
  simp only [plusBill,i,k,summarize,j,m,and_self,implies_true]
theorem subCongr {u v w z : H} (l : key u = key v) (r : key w = key z) :
    key (sub w u) = key (sub z v) := by
  obtain ⟨i,j⟩ := (key_eq _ _).mp l
  obtain ⟨k,m⟩ := (key_eq _ _).mp r
  apply (key_eq _ _).mpr
  exact ⟨by rw [timesBill,timesBill,i,k],fun t => by rw [table,table,m,j]⟩
theorem hideCongr {u v : H} (l : key u = key v) : key (hide u) = key (hide v) :=
  (key_eq _ _).mpr ⟨by rw [erasedBill,erasedBill,((key_eq _ _).mp l).1],fun _ => rfl⟩

private theorem assocE (i j k : E) : thenE (thenE i j) k = thenE i (thenE j k) := by
  apply distinguish; intro s
  simp only [compose,Option.bind_assoc]; cases denote i (cell s) <;> simp [compose]
private theorem extend {t u : H} (ht : key t ∈ keys) (hu : u ∈ generators) :
    key (seq t u) ∈ keys := by
  obtain ⟨v,hv,h⟩ := List.mem_map.mp ht
  rw [← seqCongr h (rfl : key u = key u)]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closed v hv) u hu)

private theorem hide_cases (u : H) :
    key (hide u) = key skip ∨ key (hide u) = key (hide hole) ∨
    key (hide u) = key (hide (seq hole hole)) := by
  simp only [key,skip,erasedBill]
  rcases casesD (bill u) with h|h|h|h|h|h <;> rw [h] <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

private theorem skipRight (u : H) : key (seq u skip) = key u := by
  apply (key_eq _ _).mpr
  refine ⟨by rw [plusBill]; exact Rig.az _, fun i => ?_⟩
  change thenE (summarize i u) unit = _
  cases summarize i u <;> rfl

theorem appendClosed (u t : H) (h : key t ∈ keys) : key (seq t u) ∈ keys := by
  induction u generalizing t with
  | hole => exact extend h (by simp [generators])
  | act o =>
    cases o with
    | issue | release | borrow => apply extend h; simp [generators,I,R,B]
    | probe n =>
      cases n with
      | zero =>
        rw [seqCongr (rfl : key t = key t) (show key (act (.probe 0)) = key B from rfl)]
        exact extend h (by simp [generators])
      | succ n =>
        rw [seqCongr (rfl : key t = key t) (show key (act (.probe (n+1))) = key (act (.probe 1)) by
          apply (key_eq _ _).mpr; exact ⟨rfl,fun _ => by simp [summarize,atom]⟩)]
        exact extend h (by simp [generators])
  | hide u =>
    rcases hide_cases u with e|e|e <;> rw [seqCongr (rfl : key t = key t) e]
    · rwa [skipRight]
    · exact extend h (by simp [generators])
    · exact extend h (by simp [generators])
  | seq u v i j =>
    have eq : key (seq t (seq u v)) = key (seq (seq t u) v) :=
      (key_eq _ _).mpr ⟨by simp only [plusBill,Rig.aa], fun _ => (assocE _ _ _).symm⟩
    rw [eq]; exact j _ (i t h)

theorem exhaustive (u : H) : key u ∈ keys := by
  have e : key (seq skip u) = key u :=
    (key_eq _ _).mpr ⟨by rw [plusBill]; exact Rig.za _, fun _ => rfl⟩
  rw [← e]; exact appendClosed _ _ (.head _)

theorem exactKeys (k : Key) : k ∈ keys ↔ ∃ t, key t = k := by
  constructor
  · intro h; obtain ⟨t,_,e⟩ := List.mem_map.mp h; exact ⟨t,e⟩
  · rintro ⟨t,rfl⟩; exact exhaustive t

theorem exactResponses (r : Response) : r ∈ functions ↔ ∃ t, response t = r := by
  rw [functions,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨t,_,h⟩; exact ⟨t,h⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨v,h,e⟩ := List.mem_map.mp (exhaustive t)
    exact ⟨v,h,congrArg (fun k : Key => k.2.2) e⟩

/-- The numbers of responses at grades 0, e, 1, g, mixed, top respectively. -/
def fiber (d : D) := keys.filter fun k => k.1 == d.get 0 && k.2.1 == d.get 1
theorem distribution :
    [0,e,1,g,mixed,top].map (fun d => (fiber d).length) = [6,6,26,6,26,24] := by
  decide +kernel

/-- Test a term at ordinary use, after substituting an arbitrary history. -/
def observe (u : H) (s : Bool) := denote (summarize (arrow true true) u) (cell s)

theorem ownershipTests (u v : H) :
    response u = response v ↔ ∀ w s, observe (sub w u) s = observe (sub w v) s := by
  rw [response_eq]
  constructor
  · intro e w s; unfold observe; rw [table,table,e]
  · intro h i
    obtain ⟨w,hw⟩ := allE i
    apply distinguish; intro s
    simpa only [observe,table,hw] using h w s

/-- The observational equivalence is exactly the kernel of the 94-element map. -/
theorem tests (u v : H) :
    key u = key v ↔
    (∀ b, Fits b (bill u) ↔ Fits b (bill v)) ∧
    (∀ w s, observe (sub w u) s = observe (sub w v) s) := by
  rw [key_eq,← ownershipTests,response_eq,← preciseAll]

/-- Even an encoding with no explicit table must distinguish all responses
if it implements substitution and the direct ownership observation. -/
theorem requiredResponse {Z : Type} (enc : H → Z)
    (replace : Z → Z → Z) (read : Z → Bool → Option Slot)
    (substLaw : ∀ u w, enc (sub w u) = replace (enc u) (enc w))
    (readLaw : ∀ u, read (enc u) = observe u)
    {u v : H} (eq : enc u = enc v) : response u = response v := by
  apply (ownershipTests _ _).mpr
  intro w s
  rw [← readLaw,← readLaw,substLaw,substLaw,eq]

theorem requiredKey {Z : Type} (enc : H → Z)
    (replace : Z → Z → Z) (read : Z → Bool → Option Slot) (check : Z → Grant → Prop)
    (substLaw : ∀ u w, enc (sub w u) = replace (enc u) (enc w))
    (readLaw : ∀ u, read (enc u) = observe u)
    (checkLaw : ∀ u b, check (enc u) b ↔ Fits b (bill u))
    {u v : H} (eq : enc u = enc v) : key u = key v := by
  apply (tests _ _).mpr
  exact ⟨fun b => by rw [← checkLaw,← checkLaw,eq],
    (ownershipTests _ _).mp (requiredResponse enc replace read substLaw readLaw eq)⟩

/-- The quotient operations are independent of representatives. -/
def same : Setoid H := ⟨fun u v => key u = key v, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
abbrev Algebra := Quotient same
def pack (u : H) : Algebra := Quotient.mk same u
def concat : Algebra → Algebra → Algebra :=
  Quotient.lift₂ (fun u v => pack (seq u v)) fun _ _ _ _ i j => Quotient.sound (seqCongr i j)
def replace : Algebra → Algebra → Algebra :=
  Quotient.lift₂ (fun u v => pack (sub v u)) fun _ _ _ _ i j => Quotient.sound (subCongr i j)
def erase : Algebra → Algebra :=
  Quotient.lift (fun u => pack (hide u)) fun _ _ i => Quotient.sound (hideCongr i)
def index : Algebra → {k // k ∈ keys} :=
  Quotient.lift (fun u => ⟨key u,exhaustive u⟩) fun _ _ i => Subtype.ext i
theorem exactIndex : Function.Injective index ∧ ∀ k, ∃ i, index i = k := by
  constructor
  · intro i j
    refine Quotient.inductionOn₂ i j ?_
    intro u v e
    exact Quotient.sound (show key u = key v from congrArg Subtype.val e)
  · rintro ⟨k,h⟩; obtain ⟨t,rfl⟩ := (exactKeys k).mp h; exact ⟨pack t,rfl⟩

/-- For each response, ask which runtime counts can occur with it. -/
def possible (q : Q) (f : Response) :=
  keys.any fun k => k.2.1 == q && k.2.2 == f
theorem possible_iff (q : Q) (f : Response) :
    possible q f = true ↔ ∃ t, (bill t).get 1 = q ∧ response t = f := by
  simp only [possible,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,exactKeys]
  constructor
  · rintro ⟨k,⟨t,rfl⟩,i,j⟩; exact ⟨t,i,j⟩
  · rintro ⟨t,i,j⟩; exact ⟨key t,⟨t,rfl⟩,i,j⟩
def profiles (f : Response) := (possible 0 f,possible 1 f,possible .many f)
theorem overlap :
    [(true,false,false),(false,true,false),(false,false,true),(false,true,true),(true,true,true)].map
      (fun p => (functions.filter fun f => profiles f == p).length) = [5,9,7,16,1] := by
  decide +kernel

#print axioms size
#print axioms distinctKeys
#print axioms distinctFunctions
#print axioms exactResponses
#print axioms exactIndex
#print axioms requiredKey
#print axioms distribution
#print axioms overlap
end Census

end Yuta.HistoryAlgebra
