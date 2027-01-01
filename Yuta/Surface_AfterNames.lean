import Yuta.Surface_Names
import Yuta.Surface_Machine
import Yuta.Surface_World

/-! Which information survives name resolution? Read a local through its
position in the binding table. Separately, change or erase all family
labels in machine code, including those in closures. -/
namespace Surface.Names

/-- A position in the source binding table, which can store arbitrary terms.
This is not necessarily a variable index in the kernel context. -/
def position (x : String) : List String → Option Nat
  | [] => none
  | y::ys => if x == y then some 0 else (position x ys).map Nat.succ

def readAt (values : List α) (i : Option Nat) := i.bind (values[·]?)

theorem by_position (x : String) (vars : List (String × α)) :
    vars.lookup x = readAt (vars.map Prod.snd) (position x (vars.map Prod.fst)) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨y,v⟩ := v
    by_cases h : x = y
    · subst y; simp [List.lookup, readAt, position]
    · have ne : (x == y) = false := by simp [h]
      simp only [List.lookup, ne, List.map_cons, position, Bool.false_eq_true, ↓reduceIte, ih]
      unfold readAt
      cases position x (vs.map Prod.fst) <;> rfl

theorem rename_local (x y : String) (vs ws : List (String × α))
    (same : position x (vs.map Prod.fst) = position y (ws.map Prod.fst))
    (values : vs.map Prod.snd = ws.map Prod.snd) : vs.lookup x = ws.lookup y := by
  rw [by_position,by_position y,values,same]


/-- Relabelling preserves resolution if it preserves distinctions involving
the queried name. Injectivity on every possible name is unnecessary. -/
theorem position_map (f : String → String) (x : String) (ns : List String)
    (reflects : ∀ y ∈ ns, f x = f y → x = y) :
    position (f x) (ns.map f) = position x ns := by
  induction ns with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · simp [position,h]
    · have ne : f x ≠ f y := fun eq => h (reflects y (by simp) eq)
      simp [position,h,ne,ih (fun z hz => reflects z (.tail _ hz))]

/-- All possible value tables distinguish exactly the positions, including
the unresolved case. Equal values in a particular run may hide a difference. -/
theorem position_exact (i j : Option Nat) :
    (∀ vs : List Nat, readAt vs i = readAt vs j) ↔ i = j := by
  refine ⟨fun h => ?_,by rintro rfl; intro _; rfl⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => simpa [readAt] using h (List.range (b+1))
  | some a =>
    cases j with
    | none => simpa [readAt] using h (List.range (a+1))
    | some b =>
      have ha : a < a+b+1 := by omega
      have hb : b < a+b+1 := by omega
      simpa [readAt,ha,hb] using h (List.range (a+b+1))

/-- A table-local numeric identity is enough to recover the original
spelling. A different table requires a new resolution or an explicit map. -/
theorem recover (x : String) (ns : List String) (mem : x ∈ ns) :
    readAt ns (position x ns) = some x := by
  induction ns with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : x = y
    · subst y; simp [readAt,position]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left h)
      simp [position,h,readAt] at tail ⊢
      cases e : position x ys <;> simp [e] at tail ⊢
      exact tail

theorem no_collision {x y : String} {ns : List String} (a : x ∈ ns) (b : y ∈ ns)
    (same : position x ns = position y ns) : x = y := by
  have h := recover x ns a
  rw [same,recover y ns b] at h
  exact Option.some.inj h.symm

/-- An unnamed binder increases kernel depth without adding a source name. -/
theorem anonymous_gap (b : Yuta.Term.Binder) :
    let s := (({mods := []} : Scope).push b "x").push b "_"
    position "x" (s.vars.map Prod.fst) = some 0 ∧
    s.vars.lookup "x" = some (.var 1) := by
  refine ⟨rfl,?_⟩
  simp [Scope.push, Scope.enter, Scope.mapTerms, Yuta.Term.lift, Yuta.Term.mapVars]

/-- Replace the spelling of each chosen candidate by its identity.
This maps each occurrence once, without deduplicating collisions. -/
theorem resolve_map {α β : Type} (encode : α → β) (ss : List (List α)) :
    resolve (ss.map (List.map encode)) = (resolve ss).map encode := by
  induction ss with
  | nil => rfl
  | cons xs rest ih =>
    cases xs with
    | nil => exact ih
    | cons a xs => cases xs <;> rfl

end Surface.Names

namespace Surface.Machine
open Yuta.Term

def Code.relabel (f : String → String) : Code → Code
  | .slot i => .slot i
  | .absent => .absent
  | .node k j xs => .node (f k) j (xs.map (relabel f))
  | .pair l r a b => .pair l r (relabel f a) (relabel f b)
  | .split a b => .split (relabel f a) (relabel f b)
  | .fn b => .fn (relabel f b)
  | .call a b => .call (relabel f a) (relabel f b)
  | .elim rs bs a => .elim rs (bs.map (relabel f)) (relabel f a)

def Value.relabel (f : String → String) : Value → Value
  | .absent => .absent
  | .node k j xs => .node (f k) j (xs.map (relabel f))
  | .pair l r a b => .pair l r (relabel f a) (relabel f b)
  | .fn g b => .fn (g.map (relabel f)) (b.relabel f)

variable (f : String → String)
private abbrev V := Value.relabel f
private abbrev C := Code.relabel f
private abbrev R := Except.map (ε := String) (V f)

private theorem commute {α β : Type} (a : α → α) (b : β → β) (x : E α)
    {g h : α → E β} (p : ∀ v, g (a v) = Except.map b (h v)) :
    (Except.map a x >>= g) = Except.map b (x >>= h) := by
  cases x with
  | error => rfl
  | ok v => exact p v

private theorem children (g : Code → E Value) (h : Code → E Value)
    (p : ∀ c, g (C f c) = R f (h c)) (xs : List Code) :
    (xs.map (C f)).mapM g = Except.map (List.map (V f)) (xs.mapM h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons,p,ih]
    apply commute
    intro v
    apply commute
    intro vs
    rfl

private def EvalLaw (n : Nat) := ∀ g c,
  evalWith strict n (g.map (V f)) (C f c) = R f (evalWith strict n g c)
private def DispatchLaw (n : Nat) := ∀ g rs arms v,
  dispatchWith strict n (g.map (V f)) rs (arms.map (C f)) (V f v) = R f (dispatchWith strict n g rs arms v)

private theorem mapped (v : Value) : R f (pure v) = pure (V f v) := rfl

private theorem enterLaw {n} (ih : EvalLaw f n) (a b : Value) :
    enter (evalAt n) (V f a) (V f b) = R f (enter (evalAt n) a b) := by
  cases a <;> simp only [enter,mapped,V,Value.relabel] <;> try rfl
  rename_i g c
  exact ih (b::g) c

private theorem feedLaw {n} (ih : EvalLaw f n) (dh : DispatchLaw f n)
    (g rs arms) (a : Value) (xs : List Value) (bs : List Bool) :
    feed (enter (evalAt n)) (dispatchAt n (g.map (V f)) rs (arms.map (C f)))
      (V f a) ((xs.map (V f)).zip bs) =
      R f (feed (enter (evalAt n)) (dispatchAt n g rs arms) a (xs.zip bs)) := by
  induction xs generalizing bs a with
  | nil => rfl
  | cons x xs rec =>
    cases bs with
    | nil => rfl
    | cons bit bs =>
      simp only [List.map_cons, List.zip_cons_cons,feed,Eval.field,enterLaw f ih]
      apply commute
      intro v
      cases bit
      · exact rec v bs
      · simp only [↓reduceIte,dh g rs arms x]
        apply commute
        intro u
        rw [enterLaw f ih]
        apply commute
        intro w
        exact rec w bs

private theorem both (n : Nat) : EvalLaw f n ∧ DispatchLaw f n := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ev,di⟩ := ih
    constructor
    · intro g c
      cases c <;> simp only [evalWith,Code.layer,Eval.binary,Eval.split,C,Code.relabel,mapped]
      case slot i =>
        have eq := lookupSlot_map (V f) g .absent i
        rw [show V f .absent = .absent by simp [V,Value.relabel]] at eq
        exact congrArg Except.ok eq
      case absent => simp only [V,Value.relabel] <;> rfl
      case node k j xs =>
        rw [children f _ _ (ev g)]
        apply commute
        intro vs
        simp only [mapped,V,Value.relabel] <;> rfl
      case pair l r a b =>
        rw [ev g a,ev g b]
        apply commute
        intro v
        apply commute
        intro w
        simp only [mapped,V,Value.relabel] <;> rfl
      case split a b =>
        rw [ev g a]
        apply commute
        intro v
        cases v <;> simp only [mapped,V,Value.relabel] <;> try rfl
        rename_i l r x y
        exact ev (y::x::g) b
      case fn b => simp only [V,Value.relabel] <;> rfl
      case call a b =>
        rw [ev g a,ev g b]
        apply commute
        intro v
        apply commute
        intro w
        exact enterLaw f ev v w
      case elim rs arms x =>
        rw [ev g x]
        apply commute
        intro v
        exact di g rs arms v
    · intro g rs arms v
      simp only [dispatchWith,Eval.select,Eval.applyArm]
      cases v <;> simp only [mapped,V,Value.relabel] <;> try rfl
      rename_i k j xs
      rw [List.getElem?_map]
      cases rs[j]? <;> cases arms[j]? <;> simp only [Option.map_none, Option.map_some, mapped,V,Value.relabel] <;> try rfl
      rename_i bits c
      rw [ev g c]
      apply commute
      intro a
      exact feedLaw f ev di g rs arms a xs bits

/-- Even non-injective changes of family labels commute with execution.
No assumption on the source, inputs, or depth. Errors are unchanged. -/
theorem eval_relabel (n : Nat) (g : List Value) (c : Code) :
    evalAt n (g.map (Value.relabel f)) (c.relabel f) =
      Except.map (Value.relabel f) (evalAt n g c) := (both f n).1 g c

theorem eval_erase (n : Nat) (c : Code) :
    evalAt n [] (c.relabel (fun _ => "")) =
      Except.map (Value.relabel (fun _ => "")) (evalAt n [] c) :=
  eval_relabel _ n [] c

/-- An observer of the data alone cannot recover arbitrary family identities
after erasure. The two families have identical layouts and the same tag. -/
private def twins : Yuta.Term.Env :=
  {families := [("A",true,⟨[],[⟨[],[]⟩]⟩),("B",true,⟨[],[⟨[],[]⟩]⟩)]}

theorem no_universal_view :
    ¬ ∃ observe : Value → E Yuta.Observation.View, ∀ k : String, k = "A" ∨ k = "B" →
      observe (Value.relabel (fun _ => "") (.node k 0 [])) =
        viewAt twins 1 (Value.node k 0 []) := by
  rintro ⟨observe,h⟩
  have a := h "A" (Or.inl rfl)
  have b := h "B" (Or.inr rfl)
  simp only [Value.relabel] at a b
  have e := a.symm.trans b
  change (Except.ok (Yuta.Observation.View.node "A" 0 []) : E Yuta.Observation.View) = .ok (.node "B" 0 []) at e
  have bad : ("A" : String) = "B" := by injection e with e; injection e
  exact (by decide : ("A" : String) ≠ "B") bad

end Surface.Machine

namespace Surface.Names
open Yuta.Term

theorem lookup_map (vars : List (String × Expr)) (f : Expr → Expr) (x : String) :
    (vars.map fun (y,t) => (y,f t)).lookup x = (vars.lookup x).map f := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨y,t⟩ := v
    cases eq : (x == y) <;> simp [List.lookup,eq,ih]

def captures (binder x : String) : Bool :=
  !(binder == "" || binder == "_") && x == binder

theorem lookup_push (s : Scope) (b : Binder) (name x : String) :
    (s.push b name).vars.lookup x =
      if captures name x then some (.var 0) else (s.vars.lookup x).map (lift 1) := by
  unfold Scope.push captures
  cases h : (name == "" || name == "_") <;>
    cases e : (x == name) <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, Bool.true_and, Bool.false_and, Scope.enter,Scope.mapTerms,List.lookup,lookup_map,e,List.length_cons,List.length_nil]

/-- Track one occurrence through two arbitrary binding histories. A new
binder may shadow it on both sides. Renamings need not be global bijections. -/
inductive Tracks (x y : String) : Scope → Scope → Prop
  | start {s t} (h : s.vars.lookup x = t.vars.lookup y) : Tracks x y s t
  | push {s t b c a d} (prev : Tracks x y s t) (same : captures a x = captures d y) :
      Tracks x y (s.push b a) (t.push c d)
  | enter {s t bs cs ns ms} (prev : Tracks x y s t) (same : bs.length = cs.length) :
      Tracks x y (s.enter bs ns) (t.enter cs ms)
  | act {s t f} (prev : Tracks x y s t) : Tracks x y (s.mapTerms f) (t.mapTerms f)

theorem Tracks.same {x y s t} (h : Tracks x y s t) : s.vars.lookup x = t.vars.lookup y := by
  induction h with
  | start e => exact e
  | push _ e ih => rw [lookup_push,lookup_push,e,ih]
  | enter _ e ih => simp only [Scope.enter,Scope.mapTerms,lookup_map,e,ih]
  | act _ ih => simp only [Scope.mapTerms,lookup_map,ih]

end Surface.Names
