import Yuta.Surface.Runs

/-! The strict Machine with addresses. A call shares its caller's region.
Only the consumer of the final result can end the region. -/
namespace AutoRegion.Joint
open UK2 Surface.Machine

abbrev Ptr := Option Nat
inductive Box where
  | node (key : String) (tag : Nat) (args : List Ptr)
  | pair (l r : Bool) (x y : Ptr)
  | fn (frame : List Ptr) (body : Code)
  deriving Repr

abbrev Store := Array Box
abbrev Run := StateT Store E

def save (b : Box) : Run Ptr := fun h => .ok (some h.size,h.push b)

-- A null operand is an erased value. A dangling pointer is an error.
def load : Ptr → Run (Option Box)
  | none => pure none
  | some i => fun h => match h[i]? with
    | some b => .ok (some b,h)
    | none => .error "invalid address"

def applyFn (go : List Ptr → Code → Run Ptr) (f x : Ptr) : Run Ptr := do
  match ← load f with
  | some (.fn g body) => go (x::g) body
  | _ => pure none


mutual
def eval : Nat → List Ptr → Code → Run Ptr
  | 0,_,_ => throw tooDeep
  | n+1,g,c => do
    let go := eval n g
    match c with
    | .absent => pure none
    | .slot i => pure (g[i]?.getD none)
    | .fn body => save (.fn g body)
    | .node k j xs => save (.node k j (← xs.mapM go))
    | .pair l r x y => save (.pair l r (← go x) (← go y))
    | .call f x => applyFn (eval n) (← go f) (← go x)
    | .split x body =>
      match ← load (← go x) with
      | some (.pair _ _ a b) => eval n (b::a::g) body
      | _ => pure none
    | .elim rs bs x => dispatch n g rs bs (← go x)

def dispatch : Nat → List Ptr → List (List Bool) → List Code → Ptr → Run Ptr
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,rs,bs,p => do
    match ← load p with
    | some (.node _ j xs) =>
      match rs[j]?,bs[j]? with
      | some bits,some arm =>
        feed (applyFn (eval n)) (dispatch n g rs bs) (← eval n g arm) (xs.zip bits)
      | _,_ => pure none
    | _ => pure none
end

def limit : Ptr → Nat
  | none => 0
  | some i => i+1

def Below (ps : List Ptr) (n : Nat) := ∀ p ∈ ps, limit p ≤ n

-- Proof-only projection, never inspected by the evaluator.
def Box.children : Box → List Ptr
  | .fn ps _ | .node _ _ ps => ps
  | .pair _ _ x y => [x,y]

-- A region is closed when every child is inside it. No comparison
-- between parent and child addresses occurs in the representation.
def Closed (h : Store) := ∀ {i : Nat} {b : Box}, h[i]? = some b → Below b.children h.size

-- No uniqueness premise on pointers: the same cell may occur many times.
mutual
inductive Rep (h : Store) : Value → Ptr → Prop where
  | absent : Rep h .absent none
  | fn : h[i]? = some (.fn ps body) → Many h g ps → Rep h (.fn g body) (some i)
  | pair : h[i]? = some (.pair l r p q) → Rep h x p → Rep h y q →
      Rep h (.pair l r x y) (some i)
  | node : h[i]? = some (.node k j ps) → Many h xs ps → Rep h (.node k j xs) (some i)
inductive Many (h : Store) : List Value → List Ptr → Prop where
  | nil : Many h [] []
  | cons : Rep h x p → Many h xs ps → Many h (x::xs) (p::ps)
end

inductive Grows (h : Store) : Store → Prop where
  | refl : Grows h h
  | push : Grows h s → (b : Box) → Below b.children s.size → Grows h (s.push b)

variable {h s z : Store} {v : Value} {p : Ptr} {g : List Value} {ps : List Ptr}

theorem Grows.trans (a : Grows h s) (b : Grows s z) : Grows h z := by
  induction b with
  | refl => exact a
  | push _ b ok ih => exact .push ih b ok

theorem Grows.read (a : Grows h s) {i : Nat} {b : Box} (e : h[i]? = some b) : s[i]? = some b := by
  induction a with
  | refl => exact e
  | push _ _ _ ih =>
    have lt := (Array.getElem?_eq_some_iff.mp ih).choose
    rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt),ih]

-- A change of physical coordinates acts on every pointer, including
-- captures. This operation is used only to state the representation law.
def Box.rename (σ : Nat → Nat) : Box → Box
  | .fn ps code => .fn (ps.map (Option.map σ)) code
  | .node k j ps => .node k j (ps.map (Option.map σ))
  | .pair l r p q => .pair l r (p.map σ) (q.map σ)

def Relocates (σ : Nat → Nat) (h s : Store) (live : Ptr → Prop) :=
  ∀ {i : Nat} {b : Box}, h[i]? = some b → live (some i) →
    s[σ i]? = some (b.rename σ) ∧ ∀ p ∈ b.children, live p

variable {live : Ptr → Prop} {σ : Nat → Nat}
mutual
theorem Rep.rename {v p} (r : Rep h v p) (a : Relocates σ h s live) (d : live p) : Rep s v (p.map σ) := by
  cases r with
  | absent => exact .absent
  | fn e m =>
    obtain ⟨same,sub⟩ := a e d
    exact .fn same (Many.rename m a sub)
  | node e m =>
    obtain ⟨same,sub⟩ := a e d
    exact .node same (Many.rename m a sub)
  | pair e x y =>
    obtain ⟨same,sub⟩ := a e d
    exact .pair same (Rep.rename x a (sub _ (by simp [Box.children])))
      (Rep.rename y a (sub _ (by simp [Box.children])))
theorem Many.rename {g ps} (r : Many h g ps) (a : Relocates σ h s live)
    (d : ∀ p ∈ ps, live p) : Many s g (ps.map (Option.map σ)) := by
  cases r with
  | nil => exact .nil
  | cons x xs =>
    exact .cons (Rep.rename x a (d _ (by simp)))
      (Many.rename xs a fun p e => d p (by simp [e]))
end

-- Growth, truncation and replacement preserve coordinates on live cells.
def Preserves (h s : Store) (live : Ptr → Prop) :=
  ∀ {i : Nat} {b : Box}, h[i]? = some b → live (some i) →
    s[i]? = some b ∧ ∀ p ∈ b.children, live p

theorem Preserves.identity (a : Preserves h s live) : Relocates id h s live := by
  intro i b read root
  have eq : b.rename id = b := by cases b <;> simp [Box.rename]
  rw [eq]; exact a read root

theorem Rep.move (r : Rep h v p) (a : Preserves h s live) (d : live p) : Rep s v p := by
  simpa using r.rename (σ := id) (live := live) a.identity d

theorem Many.move (r : Many h g ps) (a : Preserves h s live)
    (d : ∀ p ∈ ps, live p) : Many s g ps := by
  simpa using r.rename (σ := id) (live := live) a.identity d

theorem Grows.preserves (a : Grows h s) : Preserves h s (fun _ => True) :=
  fun e _ => ⟨a.read e,fun _ _ => trivial⟩

theorem Rep.keep (r : Rep h v p) (a : Grows h s) : Rep s v p :=
  r.move (live := fun _ => True) a.preserves trivial

theorem Many.keep (r : Many h g ps) (a : Grows h s) : Many s g ps :=
  r.move (live := fun _ => True) a.preserves fun _ _ => trivial

theorem Rep.bound (r : Rep h v p) : limit p ≤ h.size := by
  cases r with
  | absent => exact Nat.zero_le _
  | fn e _ | node e _ | pair e _ _ => exact (Array.getElem?_eq_some_iff.mp e).choose

theorem Many.bound {g ps} (r : Many h g ps) : Below ps h.size := by
  intro p e
  cases r with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp e with rfl|e
    · exact x.bound
    · exact Many.bound xs _ e

theorem Many.slot {g ps} (r : Many h g ps) (i : Nat) :
    Rep h (g[i]?.getD .absent) (ps[i]?.getD none) := by
  cases r with
  | nil => simp; exact .absent
  | cons x xs => cases i with
    | zero => exact x
    | succ j => exact Many.slot xs j

variable {α β γ δ : Type} {R : Store → α → β → Prop} {Q : Store → γ → δ → Prop}

def Sim (h : Store) (R : Store → α → β → Prop) (x : E α) (y : Run β) :=
  ∀ v, x = .ok v → ∃ p s, y.run h = .ok (p,s) ∧ Grows h s ∧ R s v p

theorem Sim.ret {x y} (r : R h x y) : Sim h R (pure x) (pure y) := by
  rintro _ e; cases e; exact ⟨_,_,rfl,.refl,r⟩

theorem Sim.bind {x : E α} {y : Run β} {f : α → E γ} {k : β → Run δ}
    (a : Sim h R x y)
    (b : ∀ {s v p}, Grows h s → R s v p → Sim s Q (f v) (k p)) :
    Sim h Q (x >>= f) (y >>= k) := by
  intro w e
  cases eq : x with
  | error => rw [eq] at e; contradiction
  | ok v =>
    rw [eq] at e
    obtain ⟨p,s,ey,ex,r⟩ := a v eq
    obtain ⟨q,z,ek,ez,t⟩ := b ex r w e
    exact ⟨q,z,by rw [StateT.run_bind,ey]; exact ek,ex.trans ez,t⟩

-- Constructor premises refer only to values already available. Use the
-- same proof whether the destination is fresh or a consumed address.
inductive Shell (h : Store) : Value → Box → Prop where
  | fn {g : List Value} {ps : List Ptr} : Many h g ps → Shell h (.fn g body) (.fn ps body)
  | node {ps : List Ptr} : Many h xs ps → Shell h (.node k j xs) (.node k j ps)
  | pair {p : Ptr} : Rep h x p → Rep h y q → Shell h (.pair l r x y) (.pair l r p q)

theorem Shell.bound {b} (r : Shell h v b) : Below b.children h.size := by
  cases r with
  | fn xs | node xs => exact xs.bound
  | pair x y => simp [Below,Box.children,x.bound,y.bound]

theorem Shell.place {b} {i : Nat} (r : Shell h v b) (load : s[i]? = some b)
    (a : Preserves h s live) (children : ∀ p ∈ b.children, live p) : Rep s v (some i) := by
  cases r with
  | fn xs => exact .fn load (xs.move a children)
  | node xs => exact .node load (xs.move a children)
  | pair x y => exact .pair load (x.move a (children _ (by simp [Box.children])))
                          (y.move a (children _ (by simp [Box.children])))

theorem Sim.saved {b : Box} {x : Value}
    (r : Shell h x b) : Sim h Rep (pure x) (save b) := by
  intro _ e; cases e
  have grow : Grows h (h.push b) := .push .refl b r.bound
  exact ⟨_,_,rfl,grow,r.place (live := fun _ => True) (by simp) grow.preserves (fun _ _ => trivial)⟩

theorem Sim.loaded {i : Nat} {b : Box} {x : E α} {k : Option Box → Run β}
    (e : h[i]? = some b) (r : Sim h R x (k (some b))) :
    Sim h R x (load (some i) >>= k) := by
  intro w eq
  obtain ⟨p,s,step,more,rep⟩ := r w eq
  have l : (load (some i)).run h = .ok (some b,h) := by simp [StateT.run,load,e]
  exact ⟨p,s,by rw [StateT.run_bind,l]; exact step,more,rep⟩

theorem fields {f : Code → E Value} {k : Code → Run Ptr}
    (ih : ∀ {s}, Grows h s → ∀ c, Sim s Rep (f c) (k c)) (xs : List Code) :
    Sim h Many (xs.mapM f) (xs.mapM k) := by
  induction xs generalizing h with
  | nil => simp only [List.mapM_nil]; exact .ret .nil
  | cons x xs rec =>
    rw [List.mapM_cons,List.mapM_cons]
    refine (ih .refl x).bind fun a v => ?_
    exact (rec (fun b => ih (a.trans b))).bind fun b vs => .ret (.cons (v.keep b) vs)

def Calls (call : Value → Value → E Value) (k : Ptr → Ptr → Run Ptr) :=
  ∀ {s f p x q}, Rep s f p → Rep s x q → Sim s Rep (call f x) (k p q)

theorem calls {go : List Value → Code → E Value} {k : List Ptr → Code → Run Ptr}
    (ih : ∀ {s g ps}, Many s g ps → ∀ c, Sim s Rep (go g c) (k ps c)) :
    Calls (enter go) (applyFn k) := by
  intro s f p x q fn arg
  cases fn with
  | absent => exact Sim.ret Rep.absent
  | fn e m => exact Sim.loaded e (ih (.cons arg m) _)
  | pair e _ _ | node e _ => exact Sim.loaded e (Sim.ret Rep.absent)

theorem feedSim {call again k rec}
    (app : Calls call k)
    (next : ∀ {s v p}, Grows h s → Rep s v p → Sim s Rep (again v) (rec p))
    (args : Many h g ps) (bits : List Bool) (fn : Rep h v p) :
    Sim h Rep (feed call again v (g.zip bits)) (feed k rec p (ps.zip bits)) := by
  induction bits generalizing h g ps v p with
  | nil => cases args <;> exact Sim.ret fn
  | cons b bs ih =>
    cases args with
    | nil => exact Sim.ret fn
    | cons x xs =>
      simp only [List.zip_cons_cons,feed]
      refine (app fn x).bind fun a f => ?_
      cases b with
      | false => exact ih (fun e => next (a.trans e)) (xs.keep a) f
      | true =>
        refine (next a (x.keep a)).bind fun b r => ?_
        refine (app (f.keep b) r).bind fun c y => ?_
        have grow := a.trans (b.trans c)
        exact ih (fun e => next (grow.trans e)) (xs.keep grow) y

-- The single evaluation induction. Both recursive entry points share
-- the same hypothesis, also when feed recursively calls the eliminator.
theorem joint (n : Nat) :
    (∀ {h g ps}, Many h g ps → ∀ c, Sim h Rep (evalAt n g c) (eval n ps c)) ∧
    (∀ {h g ps}, Many h g ps → ∀ rs bs, ∀ {v p}, Rep h v p →
      Sim h Rep (dispatchAt n g rs bs v) (dispatch n ps rs bs p)) := by
  induction n with
  | zero =>
    constructor
    · intro h g ps r c v e; rw [evalAt.eq_def] at e; contradiction
    · intro h g ps r rs bs x p d v e; rw [dispatchAt.eq_def] at e; contradiction
  | succ n ih =>
    have app : Calls (enter (evalAt n)) (applyFn (eval n)) := calls ih.1
    constructor
    · intro h g ps r c
      rw [evalAt.eq_def,eval.eq_def]
      cases c with
      | slot i => exact Sim.ret (r.slot i)
      | absent => exact Sim.ret Rep.absent
      | fn b => exact Sim.saved (.fn r)
      | node k j xs =>
        refine (fields (fun a => ih.1 (r.keep a)) xs).bind fun _ m => ?_
        exact Sim.saved (.node m)
      | pair l r' x y =>
        refine (ih.1 r x).bind fun a u => ?_
        refine (ih.1 (r.keep a) y).bind fun b v => ?_
        exact Sim.saved (.pair (u.keep b) v)
      | call f x =>
        exact (ih.1 r f).bind fun a u =>
          (ih.1 (r.keep a) x).bind fun b v => app (u.keep b) v
      | elim rs bs x => exact (ih.1 r x).bind fun a u => ih.2 (r.keep a) rs bs u
      | split x body =>
        refine (ih.1 r x).bind fun a u => ?_
        cases u with
        | absent => exact Sim.ret Rep.absent
        | fn e _ | node e _ => exact Sim.loaded e (Sim.ret Rep.absent)
        | pair e u v => exact Sim.loaded e (ih.1 (.cons v (.cons u (r.keep a))) body)
    · intro h g ps r rs bs v p val
      rw [dispatchAt.eq_def,dispatch.eq_def]
      cases val with
      | absent => exact Sim.ret Rep.absent
      | fn e _ | pair e _ _ => exact Sim.loaded e (Sim.ret Rep.absent)
      | @node i xs qs k j e m =>
        apply Sim.loaded e
        simp only
        cases rs[j]? with
        | none => exact Sim.ret Rep.absent
        | some bits =>
          cases bs[j]? with
          | none => exact Sim.ret Rep.absent
          | some arm =>
            exact (ih.1 r arm).bind fun a f =>
              feedSim app (fun b => ih.2 (r.keep (a.trans b)) rs bs) (m.keep a) bits f

-- Only the array truncation policy needs closure of the retained part.
theorem Grows.closed (a : Grows h s) (base : Closed h) : Closed s := by
  induction a with
  | refl => exact base
  | @push t _ b edges ih =>
    intro i x e p mem
    rw [Array.getElem?_push] at e
    rw [Array.size_push]
    split at e
    · cases e; exact Nat.le.step (edges p mem)
    · exact Nat.le.step (ih e p mem)

-- Any closed prefix works, including one rebuilt in a different order.
theorem Rep.cut {n : Nat} (r : Rep h v p) (base : Closed (h.shrink n))
    (ok : limit p ≤ n) : Rep (h.shrink n) v p := by
  apply r.move (live := fun p => limit p ≤ (h.shrink n).size)
  · intro i b e inside
    have lt : i < (h.shrink n).size := inside
    have read : (h.shrink n)[i]? = some b := by
      rw [Array.getElem?_eq_getElem lt,Array.getElem_shrink lt]
      exact (Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp e).choose).symm.trans e
    exact ⟨read,base read⟩
  · rw [Array.size_shrink]; exact Nat.le_min.mpr ⟨ok,r.bound⟩

theorem Grows.size (a : Grows h s) : h.size ≤ s.size := by
  induction a with
  | refl => exact Nat.le_refl _
  | push _ _ _ ih => rw [Array.size_push]; omega

theorem Grows.slice (a : Grows h s) {n} (lo : h.size ≤ n) :
    Grows h (s.shrink n) ∧ Grows (s.shrink n) s := by
  have full (x : Store) (l : x.size ≤ n) : x.shrink n = x := by
    apply Array.ext (by simp [Nat.min_eq_right l])
    intro i hi hj
    exact Array.getElem_shrink hi
  induction a with
  | refl => rw [full _ lo]; exact ⟨.refl,.refl⟩
  | @push s a b edges ih =>
    by_cases small : n ≤ s.size
    · have eq : (s.push b).shrink n = s.shrink n := by
        apply Array.ext (by simp; omega)
        intro i hi hj
        have lt : i < s.size := by simp at hj; omega
        rw [Array.getElem_shrink hi,Array.getElem_push_lt lt,Array.getElem_shrink hj]
      rw [eq]
      exact ⟨ih.1,.push ih.2 b edges⟩
    · rw [full _ (by rw [Array.size_push]; omega)]
      exact ⟨.push a b edges,.refl⟩

def run (n : Nat) (ps : List Ptr) (c : Code) (h : Store) : E (Ptr × Store) := do
  let (p,s) ← (eval n ps c).run h
  return (p,s.shrink (max h.size (limit p)))

#print axioms Rep.rename
#print axioms joint
#print axioms Rep.cut
end AutoRegion.Joint
