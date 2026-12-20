import research.K78
import research.K76Resource

namespace Research.K79
open K78

-- The smallest fixed reservation covering all branches. The exit reads
-- the selected cell in K78.model.finish, even without an explicit peek.
def demand {u : Unit} : Tree u → Heap
  | .ret b => fun j => if j = b then 1 else 0
  | .ask .peek k => fun j => max (if j = false then 1 else 0)
      (max (demand (k true) j) (demand (k false) j))
  | .ask (.put b _) k => fun j => max (if j = b then 2 else 0)
      (max (demand (k true) j) (demand (k false) j))

def Covers {u : Unit} (r : Heap) : Tree u → Prop
  | .ret b => 1 ≤ r b
  | .ask .peek k => 1 ≤ r false ∧ Covers r (k true) ∧ Covers r (k false)
  | .ask (.put b _) k => 2 ≤ r b ∧ Covers r (k true) ∧ Covers r (k false)

theorem least (r : Heap) (x : Tree u) : Covers r x ↔ ∀ j, demand x j ≤ r j := by
  induction x with
  | ret b =>
    constructor
    · intro h j; by_cases e : j = b
      · subst j; change 1 ≤ r b at h; simpa [demand] using h
      · simp [demand,e]
    · intro h; change 1 ≤ r b; simpa [demand] using h b
  | ask c k ih =>
    change Cmd at c
    cases c <;> erw [Covers,ih true,ih false] <;>
      simp only [demand] <;> grind

def Separate (l r : Heap) := ∀ b, l b + r b ≤ 2
def Fits (x y : Src) := Separate (demand x) (demand y)
def fits (x y : Src) :=
  [false,true].all fun j => decide (demand x j + demand y j ≤ 2)

theorem exactFit (x y : Src) : fits x y = true ↔ Fits x y := by
  simp [fits,Fits,Separate,Bool.forall_bool]

theorem allocate (x y : Src) :
    Fits x y ↔ ∃ l r, Covers l x ∧ Covers r y ∧ Separate l r := by
  constructor
  · intro h
    exact ⟨_,_,(least _ x).mpr (fun _ => Nat.le_refl _),(least _ y).mpr (fun _ => Nat.le_refl _),h⟩
  · rintro ⟨l,r,h,k,e⟩ b
    exact Nat.le_trans (Nat.add_le_add ((least ..).mp h b) ((least ..).mp k b)) (e b)

-- Only writes need a particular epoch. A read is protected separately
-- from interference by the allocation, not by comparing ticket numbers.
theorem recheck {g h : Heap} (x : Tree u) (v : Valid g x)
    (eq : ∀ b, 2 ≤ demand x b → g b = h b) : Valid h x := by
  induction x generalizing g h with
  | ret => trivial
  | ask c k ih =>
    change Cmd at c
    cases c with
    | peek =>
      intro b
      apply ih b (v b)
      intro j e
      apply eq
      cases b <;> simp only [demand] <;> omega
    | put b t =>
      obtain ⟨tgt,y,n⟩ := v
      have e := eq b (by simp [demand]; omega)
      refine ⟨by rw [tgt]; simp [ticket,e],ih true y ?_,ih false n ?_⟩
      · intro j z
        have same := eq j (by simp only [demand]; omega)
        simp [bump,same]
      · intro j z; apply eq; simp only [demand]; omega

-- Frame holds for either execution order and every refusal path.
theorem framed {g : Heap} (x : Tree u) (y : Src) (v : Valid g x) (w : Valid g y)
    (pair : Separate (demand x) (demand y)) :
    Post g (fun _ h => Valid h y) x := by
  induction x generalizing g with
  | ret => exact w
  | ask c k ih =>
    change Cmd at c
    cases c with
    | peek =>
      intro b
      apply ih b (v b) w
      intro j
      have z := pair j
      cases b <;> simp only [demand] at z <;> omega
    | put b t =>
      obtain ⟨tgt,l,r⟩ := v
      have still : Valid (bump g b) y := by
        apply recheck y w
        intro j e
        have z := pair j
        by_cases h : j = b
        · subst j; simp [demand] at z; omega
        · simp [bump,h]
      refine ⟨tgt,ih true l still ?_,ih false r w ?_⟩ <;>
        intro j <;> have z := pair j <;> simp only [demand] at z <;> omega

theorem bothOrders {g : Heap} {x y : Src} (v : Valid g x) (w : Valid g y)
    (pair : Fits x y) :
    Valid g (K76.bind x (fun _ _ => y)) ∧ Valid g (K76.bind y (fun _ _ => x)) :=
  ⟨(bindLaw g x (fun _ => y)).mpr (framed x y v w pair),
   (bindLaw g y (fun _ => x)).mpr (framed y x w v (fun j => Nat.add_comm _ _ ▸ pair j))⟩
end Research.K79

namespace Research.K79
open K78 K76.Shares

-- The abstract world carries named slots. Counts alone are insufficient
-- to authenticate a handoff. Allocation produces actual disjoint fragments.
abbrev Key := K70.Rights.Key
def key (g : Heap) (b : Bool) : Key := ⟨0,b.toNat,0,g b⟩
def current (g : Heap) : Current := fun i => if i < 2 then key g (decide (i ≠ 0)) else ⟨0,i,0,0⟩
theorem here (g : Heap) (b : Bool) : current g (key g b).address = key g b := by
  cases b <;> rfl

def total (g : Heap) : Part 2 := add (full (key g false)) (full (key g true))
theorem keys (g : Heap) : key g false ≠ key g true := by
  intro e
  have bad : 0 = (1 : Nat) := congrArg K70.Rights.Key.address e
  contradiction
theorem inventory (g : Heap) : valid (current g) (total g) := by
  intro k j
  by_cases h : k = key g false
  · subst k; simp [total,add,full,keys,here]
  by_cases e : k = key g true
  · subst k; simp [total,add,full,(keys g).symm,here]
  simp [total,add,full,h,e]

def takeSlot (l : Heap) (k : Key) (j : Fin 2) := decide (j.val < l (decide (k.address ≠ 0)))
def left (g l : Heap) := cut (total g) (takeSlot l)
def right (g l : Heap) := cut (total g) fun k j => !takeSlot l k j
def amount (g : Heap) (a : Part 2) (b : Bool) := a (key g b) 0 + a (key g b) 1
theorem splitSlots (g l : Heap) : join (current g) (left g l) (right g l) (total g) := by
  refine ⟨?_,inventory g⟩
  funext k j
  cases e : takeSlot l k j <;> simp [left,right,cut,add,e]

theorem amounts (g l r : Heap) (sep : Separate l r) (b : Bool) :
    amount g (left g l) b = l b ∧ r b ≤ amount g (right g l) b := by
  have z := sep b
  have q (j : Fin 2) : total g (key g b) j = 1 := by
    cases b <;> simp [total,full,add,keys,(keys g).symm]
  have eq : decide ((key g b).address ≠ 0) = b := by cases b <;> rfl
  simp [amount,left,right,cut,q,takeSlot,eq]
  have casesL : l b = 0 ∨ l b = 1 ∨ l b = 2 := by omega
  rcases casesL with e|e|e <;> simp [e] <;> omega

theorem reserve (g : Heap) (x y : Src) (pair : Fits x y) :
    ∃ a b, join (current g) a b (total g) ∧ Covers (amount g a) x ∧ Covers (amount g b) y := by
  refine ⟨_,_,splitSlots g (demand x),(least ..).mpr ?_,(least ..).mpr ?_⟩
  · intro j; exact Nat.le_of_eq (amounts g _ _ pair j).1.symm
  · intro j; exact (amounts g _ _ pair j).2

-- Handoff moves a subset of one holding to the other, never copies it.
def move (a b : Part 2) (p : Key → Fin 2 → Bool) :=
  (cut a (fun k j => !p k j), add (cut a p) b)
theorem transfer (ok : join w a b (t : Part 2)) (p : Key → Fin 2 → Bool) :
    join w (move a b p).1 (move a b p).2 t := by
  refine ⟨?_,ok.2⟩
  rw [← ok.1]
  funext k j
  cases e : p k j <;> simp [move,add,cut,e]

theorem noDouble (ok : join w a b (t : Part 2)) (k : Key) (j : Fin 2) :
    a k j + b k j ≤ 1 := by
  have z := (ok.2 k j).1
  rw [← ok.1] at z
  exact z

theorem cannotRotate (g : Heap) (b : Bool) (a : Part 2)
    (held : 0 < a (key g b) j) : ¬ valid (current (bump g b)) a := by
  intro fresh
  have e := (fresh _ _).2 held
  have eq : (key g b).address = (key (bump g b) b).address := rfl
  rw [eq,here] at e
  have bad : bump g b b = g b := congrArg K70.Rights.Key.epoch e
  simp [bump] at bad

-- Check an actual holding before dispatch. The world is supplied by
-- the trusted allocator; isolated checks cannot establish global ownership.
def launch (g : Heap) (a : Part 2) (x : Src) :=
  if [false,true].all (fun j => decide (demand x j ≤ amount g a j)) then issue g x else none

theorem launchExact (g : Heap) (a : Part 2) (x : Src) (c : Instr) :
    launch g a x = some c ↔ Covers (amount g a) x ∧ Certified g x c := by
  simp [launch,least,issueExact,Bool.forall_bool]

end Research.K79

namespace Research.K79
open K78 K76.Shares

theorem disjoint (g : Heap) {a b : Part 2} (ok : join (current g) a b t) :
    Separate (amount g a) (amount g b) := by
  intro j
  have h := noDouble ok (key g j) 0
  have k := noDouble ok (key g j) 1
  unfold amount
  omega

-- A successful launch with a globally valid allocation preserves every
-- cell in the other component's local view, including shared reads.
theorem unchanged (p : Provider S) (s : S) (a : Permit) (i : Nat)
    (x : Tree u) (j : Bool) (small : demand x j < 2)
    (e : exec p a s i (emitTree body x) = some z) :
    z.2.1 j = p.view s j := by
  induction x generalizing s i z with
  | ret b =>
    simp only [emitTree,exec] at e
    cases h : Yuta.K7.run 4 [.atom (p.get s b)] body <;> simp [h] at e
    subst z; rfl
  | ask c k ih =>
    change Cmd at c
    cases c with
    | peek =>
      simp only [emitTree,exec] at e
      split at e
      · obtain ⟨o,he,rfl⟩ := Option.map_eq_some_iff.mp e
        exact ih (z := o) true s i (by simp only [demand] at small; omega) he
      · obtain ⟨o,he,rfl⟩ := Option.map_eq_some_iff.mp e
        exact ih (z := o) false s i (by simp only [demand] at small; omega) he
    | put b _ =>
      have h : j ≠ b := by intro q; subst j; simp [demand] at small; omega
      simp only [emitTree,exec] at e
      split at e
      · obtain ⟨o,he,rfl⟩ := Option.map_eq_some_iff.mp e
        have eq := ih true (p.inc s b) (i+1) (by simp only [demand] at small; omega) he
        rw [p.writes] at eq
        simpa [K76.prepend,bump,h] using eq
      · obtain ⟨o,he,rfl⟩ := Option.map_eq_some_iff.mp e
        exact ih (z := o) false s (i+1) (by simp only [demand] at small; omega) he

theorem protectedRun {g : Heap} {l r : Part 2} (ok : join (current g) l r t)
    (p : Provider S) (s : S) (a : Permit) (i : Nat)
    (issued : launch g l x = some c)
    (proof : K76.wp (model a) x ⟨p.view s,g,i⟩ Q) :
    ∃ z, exec p a s i c = some z ∧ Q z ∧ ∀ j, 0 < amount g r j → z.2.1 j = p.view s j := by
  obtain ⟨cov,cert⟩ := (launchExact ..).mp issued
  obtain ⟨z,e,h⟩ := installed p s a i cert _ proof
  refine ⟨z,e,h,?_⟩
  intro j pos
  have bound := disjoint g ok j
  have use := (least ..).mp cov j
  have code := cert.2
  simp only [build,emitted,Option.map_some,Option.some.injEq] at code
  subst c
  exact unchanged p s a i x j (by omega) e

-- A provider can change physical representation during a loan as long
-- as the execution contract and the outstanding named claims are preserved.
theorem migrateLive (h g : Heap) (l r : Part 2) (ok : join (current g) l r t)
    (issued : launch g l x = some c) (future : Future a d i) :
    join (current g) l r t ∧ exec direct a h i c = exec packed d (migrate h) i c := by
  have cert := ((launchExact ..).mp issued).2
  have e := resume (p := direct) (q := packed) (s := h) (t := migrate h)
    (migration h).symm x cert.1 future
  exact ⟨ok,by simpa [execute,cert.2] using e⟩
end Research.K79

namespace Research.K79
open K78 K76.Shares

-- The executable linker checks both generations and independent reservations.
def linkPair (g : Heap) (x y : Src) : Option (Instr × Instr) := do
  if fits x y then return (← issue g x, ← issue g y)
  else none

theorem pairExact (g : Heap) (x y : Src) (c d : Instr) :
    linkPair g x y = some (c,d) ↔
      ∃ l r, join (current g) l r (total g) ∧ launch g l x = some c ∧ launch g r y = some d := by
  have eq : linkPair g x y = some (c,d) ↔
      Fits x y ∧ Certified g x c ∧ Certified g y d := by
    rw [← exactFit,← issueExact,← issueExact]
    unfold linkPair
    cases fits x y <;> cases issue g x <;> cases issue g y <;> simp
  rw [eq]
  constructor
  · rintro ⟨pair,v,w⟩
    obtain ⟨l,r,e,h,k⟩ := reserve g x y pair
    exact ⟨l,r,e,(launchExact ..).mpr ⟨h,v⟩,(launchExact ..).mpr ⟨k,w⟩⟩
  · rintro ⟨l,r,e,h,k⟩
    obtain ⟨cx,v⟩ := (launchExact ..).mp h
    obtain ⟨cy,w⟩ := (launchExact ..).mp k
    exact ⟨(allocate ..).mpr ⟨_,_,cx,cy,disjoint g e⟩,v,w⟩

-- Rotate one full holding without asking the uninvolved component to
-- reissue its fragments. A refusal leaves the entire original join intact.
theorem advanceKey (g : Heap) (b : Bool) :
    advance (current g) (key g b) = current (bump g b) := by
  funext j
  cases b <;> by_cases h : j = 0 <;> simp [advance,current,key,bump,K70.Rights.next,h]
  split <;> split <;> first | rfl | omega
theorem rotate (g : Heap) (b : Bool) (rest : Part 2)
    (ok : valid (current g) (add (full (key g b)) rest)) :
    valid (current (bump g b)) (add (full (key (bump g b) b)) rest) := by
  have fresh := recover _ _ _ ok
  rw [advanceKey] at fresh
  have e : K70.Rights.next (key g b) = key (bump g b) b := by simp [key,bump,K70.Rights.next]
  rwa [e] at fresh
end Research.K79
