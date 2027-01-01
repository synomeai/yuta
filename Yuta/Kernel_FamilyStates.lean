import Yuta.Kernel_History
import Yuta.Kernel_Minimality
import Yuta.Kernel_Families
import Yuta.Kernel_Iota

/-! Constructor contexts, with rejection observable. An algebra can also
declare unary actions (for instance, an allowed partial eliminator).
Only the state sort is minimized. Stored expressions are parameters.

compile works for any carrier via Quotient.lift. Its representatives need
not occupy less space. Finite.generate instead emits a numbered algebra
from finite carrier, stored-value and action lists. The guarantees use
the stated coverage proofs and concern reachable IDs. The starting carrier
should exclude unreachable inputs when only reachable behavior matters.

Check with lake env lean Yuta/Kernel_FamilyStates.lean. -/
namespace FamilyStates
open Yuta.Term Yuta.Foundation Yuta.Information

abbrev Args (X : Type) := List (Expr ⊕ X)
variable {X Y Z O A : Type}

def send (c : X → Y) (xs : Args X) : Args Y := xs.map (Sum.map id c)

structure Algebra (X A O : Type) where
  see : X → O
  build : Nat → Args X → Option X
  act : X → A → Option X

inductive Action (X A : Type) where
  | hole (tag : Nat) (left right : Args X)
  | other (a : A)

variable (s : Algebra X A O)
def next (x : X) : Action X A → Option X
  | .hole j l r => s.build j (l ++ .inr x :: r)
  | .other a => s.act x a

abbrev system := History.model s.see (next s)
abbrev State := Small (system s)
abbrev encode := save (system s)

structure Preserves (c : X → Y) (t : Algebra Y A O) : Prop where
  see : ∀ x, t.see (c x) = s.see x
  build : ∀ j xs, t.build j (send c xs) = (s.build j xs).map c
  act : ∀ x a, t.act (c x) a = (s.act x a).map c

/-- Replace children one at a time. No arity bound or independence of
sibling types is assumed. -/
theorem congr (j : Nat) (l xs ys : Args X) (eq : send (encode s) xs = send (encode s) ys) :
    (s.build j (l ++ xs)).map (encode s) = (s.build j (l ++ ys)).map (encode s) := by
  induction xs generalizing l ys with
  | nil => cases ys <;> simp_all [send]
  | cons a xs ih =>
    cases ys with
    | nil => simp [send] at eq
    | cons b ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      have rest := ih (l ++ [b]) ys tail
      simp only [List.append_assoc,List.singleton_append] at rest
      refine Eq.trans ?_ rest
      cases a <;> cases b <;> simp [Sum.map] at head
      · rw [head]
      · exact History.single s.see (next s) head (.hole j l xs)

abbrev Bundle := Quotient (indist (send (encode s)))

def cons (x : Expr ⊕ State s) (q : Bundle s) : Bundle s :=
  match x with
  | .inl v => Quotient.lift (s := indist (send (encode s))) (fun xs => minimal (send (encode s)) (.inl v :: xs))
      (fun _ _ h => (minimal_iff ..).mpr (List.cons.injEq .. |>.mpr ⟨rfl,h⟩)) q
  | .inr v => Quotient.lift₂ (s₁ := classes (system s)) (s₂ := indist (send (encode s))) (fun a xs => minimal (send (encode s)) (.inr a :: xs))
      (by
        intro a xs b ys ha h
        apply (minimal_iff ..).mpr
        exact (List.cons.injEq ..).mpr ⟨congrArg Sum.inr ((saved _).mpr ha),h⟩) v q

def bundle (xs : Args (State s)) := xs.foldr (cons s) (minimal (send (encode s)) [])

theorem packed (xs : Args X) : bundle s (send (encode s) xs) = minimal (send (encode s)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cons s (Sum.map id (encode s) a) (bundle s (send (encode s) xs)) = _
    rw [ih]
    cases a <;> rfl

def compile : Algebra (State s) A O where
  see := (reduced (system s)).view
  build j xs := Quotient.lift (s := indist (send (encode s))) (fun ys => (s.build j ys).map (encode s))
    (fun a b h => congr s j [] a b h) (bundle s xs)
  act x a := History.advance s.see (next s) x (.other a)

theorem correct : Preserves s (encode s) (compile s) where
  see _ := rfl
  act _ _ := rfl
  build j xs := by simp only [compile,packed]; rfl

def translate (c : X → Y) : Action X A → Action Y A
  | .hole j l r => .hole j (send c l) (send c r)
  | .other a => .other a

theorem oneStep {c : X → Y} {t : Algebra Y A O} (h : Preserves s c t)
    (x : X) (a : Action X A) :
    next t (c x) (translate c a) = (next s x a).map c := by
  cases a with
  | other a => exact h.act x a
  | hole j l r => simpa [next,translate,send,Sum.map] using h.build j (l ++ .inr x :: r)

theorem necessary {c : X → Y} {t : Algebra Y A O} (h : Preserves s c t) :
    Keeps c (encode s) := by
  have e := (History.exact_iff s.see (next s) c t.see
    (fun y a => next t y (translate c a))).mpr ⟨h.see, oneStep s h⟩
  exact fun _ _ eq => lower _ e eq

/-- An additional operation descends exactly when it respects the quotient. -/
theorem canRun (op : X → Z) :
    Factors op (encode s) ↔ Keeps (encode s) op :=
  (lift_iff (classes (system s)) op).trans
    ⟨fun h x y e => h x y ((saved _).mp e), fun h x y e => h x y ((saved _).mpr e)⟩

/-- Any representation with the same kernel and a section can execute
the same algebra without maintaining the source carrier. -/
def transport (c : X → Y) (read : Y → X) : Algebra Y A O where
  see y := s.see (read y)
  build j ys := (s.build j (send read ys)).map c
  act y a := (s.act (read y) a).map c

/-- For a code identifying behaviorally equal states, preserving the algebra
is equivalent to distinguishing all behaviorally different states. -/
theorem transport_iff (c : X → Y) (read : Y → X) (full : Keeps (encode s) c)
    (section_ : ∀ x, c (read (c x)) = c x) :
    Preserves s c (transport s c read) ↔ Keeps c (encode s) := by
  refine ⟨necessary s, fun sound => ?_⟩
  have eq (x) := sound _ _ (section_ x)
  have back {p q : Option X} (h : p.map (encode s) = q.map (encode s)) :
      p.map c = q.map c := by
    cases p <;> cases q <;> simp_all only [Option.map_some,Option.map_none,Option.some.injEq,
      reduceCtorEq]
    exact full _ _ h
  constructor
  · exact fun x => (stable _).see ((saved _).mp (eq x))
  · intro j xs
    apply back
    apply congr s j []
    simp only [send,List.map_map]
    apply List.map_congr_left
    intro a _
    cases a <;> simp [Sum.map,eq]
  · exact fun x a => back (History.single _ _ (eq x) (.other a))

/-! The fold uses the declaration to decide which arguments recur.
Stored fields retain their source expression. -/
def fields (childOp : Expr → Option X) : List Field → List Expr → Option (Args X)
  | [], [] => some []
  | .stored _ :: fs, x :: xs => (fields childOp fs xs).map (.inl x :: ·)
  | .child .. :: fs, x :: xs => do
    let y ← childOp x
    return .inr y :: (← fields childOp fs xs)
  | _, _ => none

def fold (key : String) (f : Family) (build : Nat → Args X → Option X) :
    Nat → Expr → Option X
  | n+1, .intro k j xs => do
    guard (k == key)
    let r ← f.rows[j]?
    let args ← fields (fold key f build n) r.fields xs
    build j args
  | _, _ => none

theorem fields_map (c : X → Y) (p : Expr → Option X) (q : Expr → Option Y)
    (h : ∀ x, q x = (p x).map c) (fs : List Field) (xs : List Expr) :
    fields q fs xs = (fields p fs xs).map (send c) := by
  induction fs generalizing xs with
  | nil => cases xs <;> rfl
  | cons a fs ih =>
    cases xs with
    | nil => cases a <;> rfl
    | cons x xs =>
      cases a <;> simp only [fields,ih,h] <;>
        cases p x <;> cases fields p fs xs <;> rfl

theorem fusion {c : X → Y} {t : Algebra Y A O} (h : Preserves s c t)
    (key : String) (f : Family) (n : Nat) (x : Expr) :
    fold key f t.build n x = (fold key f s.build n x).map c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x <;> try rfl
    rename_i k j xs
    simp only [fold,fields_map c _ _ ih]
    by_cases e : k = key
    · subst k
      simp only [guard,beq_self_eq_true,↓reduceIte,pure_bind]
      cases f.rows[j]? with
      | none => rfl
      | some r =>
        have step {U V : Type} (u : U) (g : U → Option V) : (some u >>= g) = g u := rfl
        simp only [step]
        cases fields (fold key f s.build n) r.fields xs with
        | none => rfl
        | some args => exact h.build j args
    · simp only [guard,beq_iff_eq,e,↓reduceIte]
      rfl

theorem observe_fold {c : X → Y} {t : Algebra Y A O} (h : Preserves s c t)
    (key : String) (f : Family) (n : Nat) (x : Expr) :
    (fold key f t.build n x).map t.see = (fold key f s.build n x).map s.see := by
  rw [fusion s h]
  cases fold key f s.build n x with
  | none => rfl
  | some v => exact congrArg some (h.see v)

namespace Iota
def child : Field → Bool | .child .. => true | .stored _ => false
def bits (r : Row) := r.fields.map child
def mask (recur : Bool) (r : Row) := r.fields.map fun x => recur && child x
end Iota

/-- The carrier is restricted to admissible values. The caller supplies
the domain test, including any index and stored-field checks. -/
abbrev Val (valid : Expr → Bool) := {e : Expr // valid e = true}
def source (key : String) (f : Family) (valid : Expr → Bool)
    (see : Val valid → O) (act : Val valid → A → Option (Val valid)) :
    Algebra (Val valid) A O where
  see := see
  act := act
  build j args := do
    let r ← f.rows[j]?
    guard (Iota.bits r ==
      args.map (fun a => a.isRight))
    let e := Expr.intro key j (args.map (Sum.elim id Subtype.val))
    if h : valid e then some ⟨e,h⟩ else none

/-! Connect the executable fold to the kernel's actual iota step. The
local obligation can relate arbitrary answer types to source expressions.
A recursive slot exposes the original child as well as its recursive answer. -/
namespace Iota
open Yuta.Metatheory
variable (key : String) (f : Family) (m : Expr) (arms : List Expr)
abbrev routes := f.rows.map bits
abbrev call := Expr.elim key (routes f) m arms

def Aligned (R : Expr → X → Prop) (xs : List Expr) (r : Row) (args : Args X) :=
  ∃ op : Expr → Option X, fields op r.fields xs = some args ∧
    ∀ x y, op x = some y → R (call key f m arms x) y

theorem width {op : Expr → Option X} {fs : List Field} {xs ys}
    (h : fields op fs xs = some ys) : fs.length = xs.length := by
  induction fs generalizing xs ys with
  | nil => cases xs <;> first | rfl | cases h
  | cons a fs ih =>
    cases xs with
    | nil => cases a <;> cases h
    | cons x xs =>
      cases a <;> cases hx : op x <;> cases he : fields op fs xs <;>
        simp [fields,hx,he] at h <;> exact congrArg Nat.succ (ih he)

theorem realize (build : Nat → Args X → Option X) (R : Expr → X → Prop)
    (back : ∀ {a b y}, step a = some b → R b y → R a y)
    (row : ∀ j r xs args y, f.rows[j]? = some r → Aligned key f m arms R xs r args →
      build j args = some y →
      ∃ b, arms[j]? = some b ∧ R (apps b (inputs key (routes f) m arms xs (bits r))) y)
    {n : Nat} {e : Expr} {y : X} (ok : fold key f build n e = some y) :
    R (call key f m arms e) y := by
  induction n generalizing e y with
  | zero => cases ok
  | succ n ih =>
    cases e <;> try cases ok
    rename_i k j xs
    rw [fold] at ok
    by_cases h : k = key
    · subst k
      simp only [guard,beq_self_eq_true,↓reduceIte,pure_bind] at ok
      have bindOK {U V : Type} {a : Option U} {g : U → Option V} {v : V} :
          (a >>= g) = some v ↔ ∃ z, a = some z ∧ g z = some v := Option.bind_eq_some_iff
      simp only [bindOK] at ok
      obtain ⟨r,hr,args,hargs,built⟩ := ok
      obtain ⟨b,hb,law⟩ := row j r xs args y hr ⟨_,hargs,fun _ _ => ih⟩ built
      have path : (routes f)[j]? = some (bits r) := by simp [routes,hr]
      exact back (dispatch hb path (by simpa [bits] using width hargs)) law
    · simp only [guard,beq_iff_eq,h,↓reduceIte] at ok
      cases ok

/-- The same local proof suffices after minimization. -/
theorem minimized {c : X → Y} {t : Algebra Y A O} (h : Preserves s c t)
    (R : Expr → X → Prop)
    (back : ∀ {a b y}, step a = some b → R b y → R a y)
    (row : ∀ j r xs args y, f.rows[j]? = some r → Aligned key f m arms R xs r args →
      s.build j args = some y →
      ∃ b, arms[j]? = some b ∧ R (apps b (inputs key (routes f) m arms xs (bits r))) y)
    {n : Nat} {e : Expr} {z : Y} (ok : fold key f t.build n e = some z) :
    ∃ y, R (call key f m arms e) y ∧ c y = z := by
  rw [fusion s h] at ok
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨y,realize key f m arms s.build R back row hy,eq⟩
end Iota

/-! Executable finite minimization. Start with all pairs and remove
incompatible pairs until a pass removes none. Coverage is a proof obligation:
a finite list of contexts can stand for infinitely many identical actions. -/
namespace Finite
variable [BEq X] [LawfulBEq X] [BEq O] [LawfulBEq O]
variable (states : List X) (labels : List (Action X A))

def Covers := ∀ a, (∀ x, next s x a = none) ∨
  ∃ b ∈ labels, ∀ x, next s x a = next s x b

def initial (xs : List X) := xs.flatMap fun x => xs.map (x,·)

def agree (ps : List (X × X)) : Option X → Option X → Bool
  | none,none => true
  | some x,some y => ps.contains (x,y)
  | _,_ => false

def pass (ps : List (X × X)) := ps.filter fun (x,y) =>
  s.see x == s.see y && labels.all fun a => agree ps (next s x a) (next s y a)

def solve : Nat → List (X × X) → List (X × X)
  | 0, ps => ps
  | n+1, ps =>
    let qs := pass s labels ps
    if qs.length = ps.length then ps else solve n qs

omit [LawfulBEq X] [LawfulBEq O] in
theorem fixed (n : Nat) (ps : List (X × X)) (bound : ps.length ≤ n) :
    pass s labels (solve s labels n ps) = solve s labels n ps := by
  induction n generalizing ps with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (by omega : ps.length = 0)
    subst ps
    rfl
  | succ n ih =>
    have sub : (pass s labels ps).Sublist ps := List.filter_sublist
    rw [solve]
    dsimp only
    split
    · next h => exact sub.eq_of_length_le (Nat.le_of_eq h.symm)
    · have := sub.length_le
      exact ih _ (by omega)

def pairs := solve s labels (initial states).length (initial states)

theorem pair_iff (all : ∀ x, x ∈ states) (cover : Covers s labels) (x y : X) :
    (x,y) ∈ pairs s states labels ↔ encode s x = encode s y := by
  constructor
  · intro h
    rw [History.test s.see (next s)]
    intro as
    induction as generalizing x y
    all_goals
      have hit : (x,y) ∈ pass s labels (pairs s states labels) := by
        unfold pairs; rw [fixed _ _ _ _ (Nat.le_refl _)]; exact h
      have data := (List.mem_filter.mp hit).2
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at data
    case nil => exact congrArg some data.1
    case cons a as ih =>
      rw [History.ask,History.ask]
      rcases cover a with no|⟨b,hb,eq⟩
      · rw [no,no]
      rw [eq,eq]
      have e := data.2 b hb
      cases u : next s x b <;> cases v : next s y b <;>
        simp [u,v,agree] at e ⊢
      exact ih _ _ e
  · intro eq
    have keep (n : Nat) (ps : List (X × X))
        (h : ∀ u v, encode s u = encode s v → (u,v) ∈ ps) :
        ∀ u v, encode s u = encode s v → (u,v) ∈ solve s labels n ps := by
      induction n generalizing ps with
      | zero => exact h
      | succ n ih =>
        rw [solve]
        dsimp only
        split
        · exact h
        · apply ih
          intro u v e
          apply List.mem_filter.mpr
          refine ⟨h _ _ e,?_⟩
          simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
          refine ⟨(stable _).see ((saved _).mp e),?_⟩
          intro a _
          have same := History.single s.see (next s) e a
          change (next s u a).map (encode s) = (next s v a).map (encode s) at same
          cases p : next s u a <;> cases q : next s v a <;>
            simp [p,q,agree] at same ⊢
          exact h _ _ same
    apply keep _ _ _ x y eq
    intro u v _
    exact List.mem_flatMap.mpr ⟨u,all u,List.mem_map.mpr ⟨v,all v,rfl⟩⟩

def profile (x : X) := states.map fun y => (pairs s states labels).contains (x,y)
def book := (states.map (profile s states labels)).eraseDups
def number (x : X) := (book s states labels).idxOf (profile s states labels x)

omit [LawfulBEq X] [LawfulBEq O] in
theorem entry (all : ∀ x, x ∈ states) (x : X) :
    (book s states labels)[number s states labels x]? = some (profile s states labels x) := by
  have lt : number s states labels x < (book s states labels).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,all x,rfl⟩))
  rw [List.getElem?_eq_getElem lt]
  exact congrArg some (List.getElem_idxOf lt)

theorem number_iff (all : ∀ x, x ∈ states) (cover : Covers s labels) (x y : X) :
    number s states labels x = number s states labels y ↔ encode s x = encode s y := by
  have profileEq : profile s states labels x = profile s states labels y ↔ encode s x = encode s y := by
    unfold profile
    rw [List.map_inj_left]
    constructor
    · intro h
      have e := h y (all y)
      have yes : (pairs s states labels).contains (y,y) = true := by
        simpa using (pair_iff s states labels all cover y y).mpr rfl
      rw [← e] at yes
      exact (pair_iff s states labels all cover x y).mp (by simpa using yes)
    · intro eq z _
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,pair_iff s states labels all cover,eq]
  constructor
  · intro e
    have h := entry s states labels all x
    rw [e,entry s states labels all y] at h
    exact profileEq.mp (Option.some.inj h.symm)
  · intro eq
    unfold number
    rw [profileEq.mpr eq]

variable [Inhabited X]
def representative (i : Nat) :=
  (states.find? fun x => number s states labels x == i).getD default

omit [LawfulBEq X] [LawfulBEq O] in
theorem sectionNumber (all : ∀ x, x ∈ states) (x : X) :
    number s states labels (representative s states labels (number s states labels x)) =
      number s states labels x := by
  unfold representative
  cases h : states.find? _ with
  | some y =>
    have ok := List.find?_some h
    exact beq_iff_eq.mp ok
  | none => have bad := List.find?_eq_none.mp h x (all x); simp at bad

end Finite

namespace Finite
/-- Enumerate argument tuples for a constructor in declaration order. -/
def tuples (states : List X) (stored : List Expr) : List Field → List (Args X)
  | [] => [[]]
  | a :: fs =>
    let values := match a with
      | .stored _ => stored.map Sum.inl
      | .child .. => states.map Sum.inr
    let tails := tuples states stored fs
    values.flatMap fun v => tails.map (v :: ·)

def contexts (f : Family) (states : List X) (stored : List Expr) (ops : List A) :
    List (Action X A) :=
  ops.map Action.other ++ f.rows.zipIdx.flatMap fun (row,j) =>
    (tuples states stored row.fields).flatMap fun xs =>
      (List.range xs.length).map fun i => .hole j (xs.take i) ((xs.drop i).drop 1)

theorem covers (f : Family) (states : List X) (stored : List Expr) (ops : List A)
    (actions : ∀ a, a ∈ ops)
    (shape : ∀ j xs y, s.build j xs = some y →
      ∃ r, f.rows[j]? = some r ∧ xs ∈ tuples states stored r.fields) :
    Covers s (contexts f states stored ops) := by
  intro a
  by_cases enabled : ∀ x, next s x a = none
  · exact .inl enabled
  right
  refine ⟨a,?_,fun _ => rfl⟩
  apply List.mem_append.mpr
  cases a with
  | other a => exact .inl (List.mem_map.mpr ⟨a,actions a,rfl⟩)
  | hole j l r =>
    obtain ⟨x,h⟩ := Classical.not_forall.mp enabled
    obtain ⟨y,eq⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨row,atRow,mem⟩ := shape j (l ++ .inr x :: r) y eq
    right
    refine List.mem_flatMap.mpr ⟨(row,j),List.mem_zipIdx_iff_getElem?.mpr atRow,?_⟩
    refine List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨l.length,List.mem_range.mpr ?_,?_⟩⟩
    · simp
    · simp only [List.take_left,List.drop_left]; rfl

variable [BEq X] [LawfulBEq X] [BEq O] [LawfulBEq O] [Inhabited X]

def cache {U V : Type} [BEq U] [Inhabited V] (xs : List U) (f : U → V) :=
  let entries := xs.map fun x => (x,f x)
  fun x => ((entries.find? (fun p => p.1 == x)).map Prod.snd).getD default

theorem hit {U V : Type} [BEq U] [LawfulBEq U] [Inhabited V]
    (xs : List U) (f : U → V) (x : U) (mem : x ∈ xs) : cache xs f x = f x := by
  unfold cache
  cases e : List.find? _ _ with
  | none =>
    have bad := List.find?_eq_none.mp e (x,f x) (List.mem_map.mpr ⟨x,mem,rfl⟩)
    simp at bad
  | some z =>
    have yes := List.find?_some e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    simp at yes
    subst y
    rfl

/-- The runtime closes over finite lookup tables. Only numbers returned
by the encoder are in the contract. -/
def assemble (states : List X) (ps : List (X × X)) :=
  let signature := fun x => states.map (fun y => ps.contains (x,y))
  let names := (states.map signature).eraseDups
  let c := cache states (fun x => names.idxOf (signature x))
  let read := cache (states.map c) (fun i => (states.find? fun x => c x == i).getD default)
  transport s c read

def emit (states : List X) (labels : List (Action X A)) :=
  assemble s states (pairs s states labels)

theorem emit_ok (states : List X) (labels : List (Action X A))
    (all : ∀ x, x ∈ states) (cover : Covers s labels) :
    Preserves s (number s states labels) (emit s states labels) := by
  have eq : cache states (number s states labels) = number s states labels :=
    funext fun x => hit _ _ x (all x)
  change Preserves s (number s states labels)
    (transport s (cache states (number s states labels))
      (cache (states.map (cache states (number s states labels)))
        (fun i => (states.find? fun x => cache states (number s states labels) x == i).getD default)))
  rw [eq]
  have exactCode := number_iff s states labels all cover
  refine (transport_iff s _ _ (fun x y => (exactCode x y).mpr) ?_).mpr
    (fun x y => (exactCode x y).mp)
  · intro x
    rw [hit _ _ _ (List.mem_map.mpr ⟨x,all x,rfl⟩)]
    exact sectionNumber s states labels all x

/-- The generated IDs retain the least set of distinctions among exact
Nat encodings. The lower bound in necessary works for any carrier. -/
theorem least (states : List X) (labels : List (Action X A))
    (all : ∀ x, x ∈ states) (cover : Covers s labels) :
    Yuta.Minimality.Least (fun c : X → Nat => ∃ t, Preserves s c t)
      (fun c (p : X × X) => c p.1 ≠ c p.2) (number s states labels) := by
  refine ⟨⟨_,emit_ok s states labels all cover⟩,?_⟩
  rintro c ⟨t,h⟩ ⟨x,y⟩ diff same
  exact diff ((number_iff s states labels all cover x y).mpr (necessary s h x y same))

def generate (f : Family) (states : List X) (stored : List Expr) (ops : List A) :=
  emit s states (contexts f states stored ops)

theorem generate_ok (f : Family) (states : List X) (stored : List Expr) (ops : List A)
    (all : ∀ x, x ∈ states) (actions : ∀ a, a ∈ ops)
    (shape : ∀ j xs y, s.build j xs = some y →
      ∃ r, f.rows[j]? = some r ∧ xs ∈ tuples states stored r.fields) :
    Preserves s (number s states (contexts f states stored ops)) (generate s f states stored ops) :=
  emit_ok s states _ all (covers s f states stored ops actions shape)
end Finite

namespace Binary
open Finite
def recField := Field.child .linear []
def tree : Family := ⟨[],[⟨[],[]⟩,⟨[recField,recField],[]⟩]⟩
def leaf := Expr.intro "T" 0 []
def fork (x y : Expr) := Expr.intro "T" 1 [x,y]

/-- Input summary counts leaves modulo six. The public observation
asks for divisibility by three. -/
def count (n : Nat) : Algebra (Fin (n+1)) Empty Bool where
  see x := x.val % 3 == 0
  build
    | 0, [] => some 1
    | 1, [.inr x,.inr y] => some (x+y)
    | _, _ => none
  act _ a := nomatch a

abbrev six := count 5
def states := List.finRange 6
def labels : List (Action (Fin 6) Empty) := contexts tree states [] []
theorem all (x) : x ∈ states := List.mem_finRange x

theorem covered : Covers six labels := by
  apply covers six tree states [] [] (fun a => nomatch a)
  intro j xs y eq
  change (count 5).build j xs = some y at eq
  simp only [count] at eq
  split at eq
  · exact ⟨⟨[],[]⟩,rfl,by simp [tuples]⟩
  · rename_i x z
    refine ⟨⟨[recField,recField],[]⟩,rfl,?_⟩
    simp [recField,tuples,states,List.mem_finRange]
  · contradiction

def small := generate six tree states [] []

theorem small_ok : Preserves six (number six states labels) small :=
  emit_ok six _ _ all covered

theorem treeFusion (n : Nat) (t : Expr) :
    fold "T" tree small.build n t = (fold "T" tree six.build n t).map (number six states labels) :=
  fusion six small_ok _ _ _ _

def residue (x : Fin 6) : Fin 3 := ⟨x.val % 3,by omega⟩

theorem threeSuffice : Preserves six residue (count 2) where
  see := by decide
  act _ a := nomatch a
  build j xs := by
    have add : ∀ x y : Fin 6, residue x + residue y = residue (x+y) := by decide
    match j, xs with
    | 0, [] => rfl
    | 0, _::_ => rfl
    | 1, [] => rfl
    | 1, [.inr x,.inr y] => exact congrArg some (add x y)
    | 1, [.inr _] | 1, .inl _ :: _ | 1, .inr _ :: .inl _ :: _
    | 1, .inr _ :: .inr _ :: _ :: _ | _+2, _ => rfl

/-- Three states are necessary even when the target is allowed any
representation. A single additional leaf separates residues 1 and 2. -/
theorem threeRequired {C : Type} {t : Algebra C Empty Bool} {c : Fin 6 → C}
    (h : Preserves six c t) :
    Function.Injective (fun i : Fin 3 => c (Fin.castLE (by decide : 3 ≤ 6) i)) := by
  let embed := Fin.castLE (by decide : 3 ≤ 6)
  have sep : ∀ i j : Fin 3, six.see (embed i) = six.see (embed j) →
      six.see (embed i + 1) = six.see (embed j + 1) → i = j := by
    unfold embed
    decide
  intro i j eq
  have same := necessary six h (embed i) (embed j) eq
  have later := History.single six.see (next six) same (.hole 1 [] [.inr 1])
  have shifted : encode six (embed i + 1) = encode six (embed j + 1) := Option.some.inj later
  exact sep i j ((stable _).see ((saved _).mp same)) ((stable _).see ((saved _).mp shifted))

#guard (book six states labels).length == 3
#guard (fold "T" tree small.build 3 (fork leaf (fork leaf leaf))).map small.see == some true
#guard (fold "T" tree small.build 2 (fork leaf leaf)).map small.see == some false
#guard (fold "T" tree small.build 2 (.intro "T" 1 [leaf])).isNone
#guard (fold "T" tree (compile six).build 3 (fork leaf (fork leaf leaf))).map
  (compile six).see == some true

/-- A new partial action makes the old merging invalid. -/
def guarded : Algebra (Fin 6) Unit Bool where
  see := six.see
  build := six.build
  act x _ := if x == 0 then none else some x

theorem guardDistinguishes : encode guarded 0 ≠ encode guarded 3 := by
  intro h
  have eq := History.single guarded.see (next guarded) h (.other ())
  cases eq

theorem sixRequired {C : Type} {t : Algebra C Unit Bool} {c : Fin 6 → C}
    (h : Preserves guarded c t) : Function.Injective c := by
  have sep : ∀ x y : Fin 6, (∀ z : Fin 6, (x+z == 0) = (y+z == 0)) → x = y := by
    decide
  intro x y e
  apply sep
  intro z
  have same := necessary guarded h x y e
  have step := History.single guarded.see (next guarded) same (.hole 1 [] [.inr z])
  have shifted : encode guarded (x+z) = encode guarded (y+z) := Option.some.inj step
  have obs := History.single guarded.see (next guarded) shifted (.other ())
  change (guarded.act (x+z) ()).map (encode guarded) =
    (guarded.act (y+z) ()).map (encode guarded) at obs
  cases a : (x+z == 0) <;> cases b : (y+z == 0) <;> simp only [guarded,a,b,Bool.false_eq_true,↓reduceIte,Option.map_none,Option.map_some,reduceCtorEq] at obs ⊢

#guard (book guarded states (contexts tree states [] [()])).length == 6

/-- The quotient also works directly over source expressions. The sample
domain has no index constraints. -/
def raw := source "T" tree (fun _ => true)
  (fun x => match x.val with | .intro _ j _ => j | _ => 0)
  (fun _ (a : Empty) => nomatch a)

#guard (fold "T" tree (compile raw).build 3 (fork leaf (fork leaf leaf))).map
  (compile raw).see == some 1

end Binary

#print axioms correct
#print axioms necessary
#print axioms canRun
#print axioms fusion
#print axioms Iota.minimized
#print axioms observe_fold
#print axioms Finite.pair_iff
#print axioms Finite.number_iff
#print axioms Finite.generate_ok
#print axioms Finite.least
#print axioms Binary.treeFusion
#print axioms Binary.threeRequired
#print axioms Binary.threeSuffice
#print axioms Binary.sixRequired

end FamilyStates
