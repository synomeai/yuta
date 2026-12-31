import research.C3

/-! The source must terminate on the arguments the client is entitled to give.
This is a predicate of the independent source semantics, with no kernel. -/
namespace Yuta.Computation.Contracts
open Surface Reread Yuta.Metatheory
open Yuta.Term hiding Val
open Meaning (Val evalAt applyAt)
open Yuta.Admission.Moves (Ev Shut El)
open C3 (force stuck)

abbrev Spec := Val → Prop
def Returns (a : List Surface.Spec) (f x : Val) (Q : Spec) :=
  ∃ y, Meaning.Comp.gives (applyAt a · f [x]) y ∧ Q y
def Arrow (a : List Surface.Spec) (P : Spec) (Q : Val → Spec) : Spec :=
  fun f => ∀ x, P x → Returns a f x (Q x)
def Pair (P : Spec) (Q : Val → Spec) : Spec :=
  fun v => ∃ x y, v = .pair x y ∧ P x ∧ Q x y
def AtValue (x : Val) : Spec := fun y => y = x

variable {a : List Surface.Spec} {x y f : Val} {P : Spec} {Q : Val → Spec}

theorem returns_unique {z} (h : Meaning.Comp.gives (applyAt a · f [x]) y)
    (g : Meaning.Comp.gives (applyAt a · f [x]) z) : y = z := by
  obtain ⟨n,u⟩ := h
  obtain ⟨m,v⟩ := g
  exact Option.some.inj ((applyUp (Nat.le_max_left n m) u).symm.trans
    (applyUp (Nat.le_max_right n m) v))

/-- An application has no additional premise about source execution. -/
def Live (d : Kernel) (M : Marks) (a : List Surface.Spec) (A : Expr) (P : Spec)
    (v : Val) (t : Expr) (z : Machine.Value) := P v ∧ Realizes d M a A v t z

theorem Live.apply {d M k m X B t u vf vx}
    (fn : Live d M a (.pi k m X B) (Arrow a P Q) f t vf)
    (arg : Live d M a X P x u vx) (sh : Shut u) :
    ∃ y, Meaning.Comp.gives (applyAt a · f [x]) y ∧
      Machine.Runs (fun n => Machine.enter (Machine.evalAt n) vf vx)
        (Live d M a (Yuta.Term.subst [u] B) (Q x) y (.app t u)) := by
  obtain ⟨o,ev,post⟩ := fn.1 _ arg.1
  obtain ⟨z,r,loads⟩ := fn.2.apply arg.2 sh ev
  exact ⟨o,ev,z,⟨post,r⟩,loads⟩

def zero := Val.con "Z" []

theorem bad (a : List Surface.Spec) (S : Spec) : ¬ Returns a stuck zero S := by
  rintro ⟨v,⟨n,h⟩,_⟩
  cases ((C3.never a n zero).symm.trans h)

def identity (p : Pos) := Val.fn "M" [] ["x"] (.name p "x" [])

theorem idLive (a : List Surface.Spec) (P : Spec) (p : Pos) :
    Arrow a P AtValue (identity p) := by
  intro v _
  exact ⟨v,⟨2,rfl⟩,rfl⟩

/-- Exact weakest precondition for force, for any requested result predicate.
The two runs need not use the same depth. -/
theorem force_iff {p q r : Pos} {S : Spec} :
    Returns a (force p q r) f S ↔ Returns a f zero S := by
  have up : isUpper "Z" = true := by decide
  have step (n : Nat) : applyAt a (n+3) (force p q r) [f] = applyAt a (n+1) f [zero] := by
    simp [force,applyAt,evalAt,local_,up,List.lookup,zero]
  constructor
  · rintro ⟨v,⟨n,h⟩,ok⟩
    have e := applyUp (show n ≤ n+3 by omega) h
    rw [step] at e
    exact ⟨v,⟨_,e⟩,ok⟩
  · rintro ⟨v,⟨n,h⟩,ok⟩
    exact ⟨v,⟨n+3,(step n).trans (applyUp (Nat.le_succ _) h)⟩,ok⟩

theorem forceLive {p q r : Pos} {S : Spec} :
    Arrow a (fun f => Returns a f zero S) (fun _ => S) (force p q r) :=
  fun _ h => force_iff.mpr h

/-- Totality on all inputs is strictly stronger than needed. -/
def partialFn := Val.fn "M" [] ["x"]
  (.cases {} (.name {} "x" []) "" [(.ctor {} "Z" [],.name {} "Z" [])])

theorem strict (a : List Surface.Spec) :
    Returns a partialFn zero (AtValue zero) ∧
    ¬ Arrow a (fun _ => True) (fun _ _ => True) partialFn := by
  refine ⟨⟨zero,⟨3,rfl⟩,rfl⟩,?_⟩
  intro h
  obtain ⟨v,⟨n,e⟩,_⟩ := h (.con "S" [zero]) trivial
  have no : applyAt a n partialFn [.con "S" [zero]] = none := by
    match n with
    | 0 | 1 | 2 | _+3 => rfl
  cases (no.symm.trans e)

/-- What every checked program already supplies. This works both for build
and any other builder, including programs with open Specs. -/
theorem original {prepare input} (c : CheckedWorld prepare input) :
    ∃ full, c.world.written input = .ok full := by
  obtain ⟨b,⟨_,_,ok⟩,eq⟩ := c.valid
  rw [← eq]
  cases h : b.core.written input with
  | ok f => exact ⟨f,rfl⟩
  | error =>
    unfold Reread.everything Reread.everythingWith at ok
    rw [h] at ok
    obtain ⟨_,_,ok⟩ := Reread.passed ok
    cases ok

/-- A basis of names suffices for any finite assembly by application.
Leaves may be imported or supplied by a client. No premise about the
source answer of a compound expression occurs in the derivation. -/
inductive Assembly (d : Kernel) (M : Marks) (a : List Surface.Spec)
    (leaf : String → Val → Expr → Expr → Spec → Prop) :
    Expr → Expr → Spec → Type where
  | name {v t A P} (x : String) (h : leaf x v t A P) : Assembly d M a leaf t A P
  | app {t u k m X B P R} (fn : Assembly d M a leaf t (.pi k m X B) (Arrow a P (fun _ => R)))
      (arg : Assembly d M a leaf u X P) (sh : Shut u) :
      Assembly d M a leaf (.app t u) (Yuta.Term.subst [u] B) R

variable {d : Kernel} {M : Marks} {leaf : String → Val → Expr → Expr → Spec → Prop}
inductive Trace (d : Kernel) (M : Marks) (a : List Surface.Spec)
    (leaf : String → Val → Expr → Expr → Spec → Prop) :
    ∀ {t A P}, Assembly d M a leaf t A P → Val → Machine.Value → Prop where
  | name {x v t A P z} {h : leaf x v t A P}
      (found : Live d M a A P v t z) : Trace d M a leaf (.name x h) v z
  | app {t u k m X B P R f x vf vx y z}
      {fn : Assembly d M a leaf t (.pi k m X B) (Arrow a P (fun _ => R))}
      {arg : Assembly d M a leaf u X P} {sh : Shut u}
      (l : Trace d M a leaf fn f vf) (r : Trace d M a leaf arg x vx)
      (src : Meaning.Comp.gives (applyAt a · f [x]) y)
      (vm : ∃ n, ∀ i ≥ n, Machine.enter (Machine.evalAt i) vf vx = .ok z) :
      Trace d M a leaf (.app fn arg sh) y z

theorem assemble {t A P} (e : Assembly d M a leaf t A P)
    (basis : ∀ x v t A P, leaf x v t A P → ∃ z, Live d M a A P v t z) :
    ∃ v z, Trace d M a leaf e v z ∧ Live d M a A P v t z := by
  induction e with
  | name x h =>
    obtain ⟨z,l⟩ := basis _ _ _ _ _ h
    exact ⟨_,z,.name l,l⟩
  | app _ _ sh ih jh =>
    obtain ⟨f,vf,hf,lf⟩ := ih
    obtain ⟨x,vx,hx,lx⟩ := jh
    obtain ⟨y,src,z,live,vm⟩ := lf.apply lx sh
    exact ⟨y,z,.app hf hx src vm,live⟩

/-- The entry in the linked kernel is related at *every* index to the
actual closure in the original source. -/
def Entry (w : World) (full : List Surface.Spec) (m x : String) (P : Spec) :=
  let d := w.env.kernel
  let t := Expr.global (m ++ "." ++ x)
  ∃ e : FnEntry, ∃ f : FnInfo, w.fns.lookup (m ++ "." ++ x) = some e ∧
    e.state = .done f ∧ f.key = m ++ "." ++ x ∧ d.accepts t f.ty = true ∧
    ∃ v, Meaning.Runs full m [] (.name {} x []) v ∧
      Machine.Runs (fun n => d.loadAt n t)
        (Live d (marksOf ((wholeOf full w).map (·.piece))) full (placed d f.ty) P v (placed d t))

/-- A reusable declaration certificate. The local source obligation concerns
only termination; partial correctness is supplied independently by Program. -/
def entry? (w : World) (full : List Surface.Spec) (m x : String) (P : Spec)
    (prove : (v : Val) → Option (Shown (P v))) :
    Option (Shown (Entry w full m x P)) := do
  let d := w.env.kernel
  let ps := wholeOf full w
  let ⟨cert⟩ ← Reread.certify d ps full
  let ⟨(p,g),nm⟩ ← meant? (ps.map (·.piece)) m x
  let key := m ++ "." ++ x
  match h : w.fns.lookup key with
  | none => none
  | some e =>
    match st : e.state with
    | .done f =>
      let ⟨eq⟩ ← same? f.key key
      let ⟨ok⟩ ← sure (d.accepts (.global key) f.ty = true)
      let ⟨closed⟩ ← sure (d.module.items.all (·.body.isSome) = true)
      let ⟨term⟩ ← even? (placed d (.global key)) (p.map.act (.global g.key))
      let ⟨ty⟩ ← even? (placed d f.ty) (p.map.act g.ty)
      match ev : evalAt full 1 m [] (.name {} x []) with
      | none => none
      | some v => do
        let ⟨progress⟩ ← prove v
        some ⟨by
          obtain ⟨vw,joined,name⟩ := nm
          have rel := fun K => (cert.program.right cert.declared cert.closed joined name ev K).conv term ty
          obtain ⟨z,real,vm⟩ := realize_load (List.all_eq_true.mp closed) ok rel
          exact ⟨e,f,h,st,eq,ok,v,⟨1,ev⟩,z,⟨progress,real⟩,vm⟩⟩
    | _ => none

def force? (a : List Surface.Spec) (v : Val) :
    Option (Shown (∀ S, Arrow a (fun f => Returns a f zero S) (fun _ => S) v)) :=
  match v with
  | .fn "M" [] ["f"] (.call _ (.name _ "f" []) [.name _ "Z" []]) => some ⟨fun _ => forceLive⟩
  | _ => none

def identity? (a : List Surface.Spec) (v : Val) :
    Option (Shown (∀ P, Arrow a P AtValue v)) :=
  match v with
  | .fn "M" [] ["x"] (.name _ "x" []) => some ⟨fun P => idLive a P _⟩
  | _ => none
end Yuta.Computation.Contracts
