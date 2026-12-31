import Yuta.Kernel.Runs

/-! The strict Machine with addresses. A call shares its caller's region.
Only the consumer of the final result can end the region. -/
namespace AutoRegion.Joint
open Yuta.Term Surface.Machine

abbrev Ptr := Option Nat
/-- A physical cell shares the logical value’s body type. Its edges are pointers. -/
inductive BoxOf (B : Type) where
  | node (key : String) (tag : Nat) (args : List Ptr)
  | pair (l r : Bool) (x y : Ptr)
  | fn (frame : List Ptr) (body : B)
  deriving Repr

variable {B : Type}
-- Proof-only projection, never inspected by the evaluator.
def BoxOf.children : BoxOf B → List Ptr
  | .fn ps _ | .node _ _ ps => ps
  | .pair _ _ x y => [x,y]

def limit : Ptr → Nat
  | none => 0
  | some i => i+1

def Below (ps : List Ptr) (n : Nat) := ∀ p ∈ ps, limit p ≤ n

-- The reference accepts any body. Direct execution requires evidence that
-- each captured body was generated. Repeated pointers confer no write rights.
mutual
inductive RepFor (valid : B → Prop) (h : Array (BoxOf B)) : WithBody B → Ptr → Prop where
  | absent : RepFor valid h .absent none
  | fn : h[i]? = some (.fn ps body) → valid body → ManyFor valid h g ps → RepFor valid h (.fn g body) (some i)
  | pair : h[i]? = some (.pair l r p q) → RepFor valid h x p → RepFor valid h y q →
      RepFor valid h (.pair l r x y) (some i)
  | node : h[i]? = some (.node k j ps) → ManyFor valid h xs ps → RepFor valid h (.node k j xs) (some i)
inductive ManyFor (valid : B → Prop) (h : Array (BoxOf B)) : List (WithBody B) → List Ptr → Prop where
  | nil : ManyFor valid h [] []
  | cons : RepFor valid h x p → ManyFor valid h xs ps → ManyFor valid h (x::xs) (p::ps)
end

section
variable {valid : B → Prop} {h s : Array (BoxOf B)} {v : WithBody B} {p : Ptr}
  {g : List (WithBody B)} {ps : List Ptr}
-- A change of physical coordinates acts on every pointer, including
-- captures. This operation is used only to state the representation law.
def BoxOf.rename (σ : Nat → Nat) : BoxOf B → BoxOf B
  | .fn ps code => .fn (ps.map (Option.map σ)) code
  | .node k j ps => .node k j (ps.map (Option.map σ))
  | .pair l r p q => .pair l r (p.map σ) (q.map σ)

def Relocates (σ : Nat → Nat) (h s : Array (BoxOf B)) (live : Ptr → Prop) :=
  ∀ {i : Nat} {b : BoxOf B}, h[i]? = some b → live (some i) →
    s[σ i]? = some (b.rename σ) ∧ ∀ p ∈ b.children, live p

variable {live : Ptr → Prop} {σ : Nat → Nat}
mutual
theorem RepFor.rename {v p} (r : RepFor valid h v p) (a : Relocates σ h s live) (d : live p) : RepFor valid s v (p.map σ) := by
  cases r with
  | absent => exact .absent
  | fn e ok m =>
    obtain ⟨same,sub⟩ := a e d
    exact .fn same ok (ManyFor.rename m a sub)
  | node e m =>
    obtain ⟨same,sub⟩ := a e d
    exact .node same (ManyFor.rename m a sub)
  | pair e x y =>
    obtain ⟨same,sub⟩ := a e d
    exact .pair same (RepFor.rename x a (sub _ (by simp [BoxOf.children])))
      (RepFor.rename y a (sub _ (by simp [BoxOf.children])))
theorem ManyFor.rename {g ps} (r : ManyFor valid h g ps) (a : Relocates σ h s live)
    (d : ∀ p ∈ ps, live p) : ManyFor valid s g (ps.map (Option.map σ)) := by
  cases r with
  | nil => exact .nil
  | cons x xs =>
    exact .cons (RepFor.rename x a (d _ (by simp)))
      (ManyFor.rename xs a fun p e => d p (by simp [e]))
end

-- Growth, truncation and replacement preserve coordinates on live cells.
def Preserves (h s : Array (BoxOf B)) (live : Ptr → Prop) :=
  ∀ {i : Nat} {b : BoxOf B}, h[i]? = some b → live (some i) →
    s[i]? = some b ∧ ∀ p ∈ b.children, live p

theorem Preserves.identity (a : Preserves h s live) : Relocates id h s live := by
  intro i b read root
  have eq : b.rename id = b := by cases b <;> simp [BoxOf.rename]
  rw [eq]; exact a read root

theorem RepFor.move (r : RepFor valid h v p) (a : Preserves h s live) (d : live p) : RepFor valid s v p := by
  simpa using r.rename (σ := id) (live := live) a.identity d

theorem ManyFor.move (r : ManyFor valid h g ps) (a : Preserves h s live)
    (d : ∀ p ∈ ps, live p) : ManyFor valid s g ps := by
  simpa using r.rename (σ := id) (live := live) a.identity d

/-- A continuation protects its roots and their reachable cells. Different
steps may use different closed supersets of those roots. -/
def Retains (roots : Ptr → Prop) (h s : Array (BoxOf B)) :=
  ∃ frame : Ptr → Prop, (∀ p, roots p → frame p) ∧ Preserves h s frame

variable {roots : Ptr → Prop} {u : Array (BoxOf B)}

theorem Retains.refl : Retains roots h h :=
  ⟨fun _ => True,fun _ _ => trivial,fun e _ => ⟨e,fun _ _ => trivial⟩⟩

theorem Retains.trans (a : Retains roots h s) (b : Retains roots s u) : Retains roots h u := by
  obtain ⟨l,hl,left⟩ := a
  obtain ⟨r,hr,right⟩ := b
  refine ⟨fun p => l p ∧ r p,fun p d => ⟨hl p d,hr p d⟩,?_⟩
  intro i cell hit live
  obtain ⟨mid,x⟩ := left hit live.1
  obtain ⟨out,y⟩ := right mid live.2
  exact ⟨out,fun p m => ⟨x p m,y p m⟩⟩


theorem Retains.restrict {more : Ptr → Prop} (a : Retains more h s)
    (sub : ∀ p, roots p → more p) : Retains roots h s := by
  obtain ⟨frame,inside,keep⟩ := a
  exact ⟨frame,fun p d => inside _ (sub p d),keep⟩

theorem Retains.one (a : Retains roots h s) (d : roots p) (x : RepFor valid h v p) :
    RepFor valid s v p := by
  obtain ⟨_,inside,keep⟩ := a
  exact x.move keep (inside _ d)

theorem Retains.many (a : Retains roots h s) (d : ∀ p ∈ ps, roots p)
    (x : ManyFor valid h g ps) : ManyFor valid s g ps := by
  obtain ⟨_,inside,keep⟩ := a
  exact x.move keep fun p m => inside _ (d p m)

theorem RepFor.bound (r : RepFor valid h v p) : limit p ≤ h.size := by
  cases r with
  | absent => exact Nat.zero_le _
  | fn e _ _ | node e _ | pair e _ _ => exact (Array.getElem?_eq_some_iff.mp e).choose

theorem ManyFor.bound {g ps} (r : ManyFor valid h g ps) : Below ps h.size := by
  intro p e
  cases r with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp e with rfl|e
    · exact x.bound
    · exact ManyFor.bound xs _ e

theorem ManyFor.slot {g ps} (r : ManyFor valid h g ps) (i : Nat) :
    RepFor valid h (g[i]?.getD .absent) (ps[i]?.getD none) := by
  cases r with
  | nil => simp; exact .absent
  | cons x xs => cases i with
    | zero => exact x
    | succ j => exact ManyFor.slot xs j

end

abbrev Box := BoxOf Code
@[match_pattern] abbrev Box.node := @BoxOf.node Code
@[match_pattern] abbrev Box.pair := @BoxOf.pair Code
@[match_pattern] abbrev Box.fn := @BoxOf.fn Code

abbrev Rep := RepFor (fun _ : Code => True)
abbrev Many := ManyFor (fun _ : Code => True)

abbrev Store := Array Box
abbrev Run := StateT Store E

def save (b : Box) : Run Ptr := fun h => .ok (some h.size,h.push b)

-- A null operand is an erased value. A dangling pointer is an error.
def load : Ptr → Run (Option Box)
  | none => pure none
  | some i => fun h => match h[i]? with
    | some b => .ok (some b,h)
    | none => .error "invalid address"

@[inline] abbrev applyWith {T : Type} {M : Type → Type} [Monad M]
    (read : Ptr → M (Option (BoxOf T))) (go : List Ptr → T → M Ptr) (f x : Ptr) : M Ptr := do
  match ← read f with
  | some (.fn g body) => Eval.beta go x g body
  | _ => pure none

def applyFn (go : List Ptr → Code → Run Ptr) (f x : Ptr) : Run Ptr :=
  applyWith load go f x

/-- The existing tag chooses both the method and its continuation.
Ordinary dispatch simply executes the method. No tag is returned. -/
@[inline] def withArm {α : Type} (go : List Ptr → Code → Run Ptr) (again : Ptr → Run Ptr)
    (g : List Ptr) (rs : List (List Bool)) (bs : List Code)
    (k : Option Nat → Run Ptr → α) : Option Box → α
  | some (.node _ j xs) =>
    Eval.select rs bs j (fun _ => k none (pure none)) fun bits arm =>
      k (some j) (Eval.applyArm (go g) (Val.strictFields (applyFn go) again) arm xs bits)
  | _ => k none (pure none)

mutual
def eval : Nat → List Ptr → Code → Run Ptr
  | 0,_,_ => throw tooDeep
  | n+1,g,c =>
    Code.layer (eval n) (dispatch n) none
      (fun env b => save (.fn env b)) (fun k j vs => save (.node k j vs))
      (fun l r a b => save (.pair l r a b)) (applyFn (eval n))
      (fun p next => do
        match ← load p with
        | some (.pair _ _ a b) => next a b
        | _ => pure none) g c

def dispatch : Nat → List Ptr → List (List Bool) → List Code → Ptr → Run Ptr
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,rs,bs,p =>
    load p >>= withArm (eval n) (dispatch n g rs bs) g rs bs (fun _ work => work)
end

-- A region is closed when every child is inside it. No comparison
-- between parent and child addresses occurs in the representation.
def ClosedFor (h : Array (BoxOf B)) := ∀ {i : Nat} {b}, h[i]? = some b → Below b.children h.size

abbrev Closed := @ClosedFor Code

inductive Grows (h : Store) : Store → Prop where
  | refl : Grows h h
  | push : Grows h s → (b : Box) → Below b.children s.size → Grows h (s.push b)

variable {h s z : Store} {v : Value} {p : Ptr} {g : List Value} {ps : List Ptr}

theorem Grows.trans (a : Grows h s) (b : Grows s z) : Grows h z := by
  induction b with
  | refl => exact a
  | push _ b ok ih => exact .push ih b ok

theorem Grows.size (a : Grows h s) : h.size ≤ s.size := by
  induction a with
  | refl => exact Nat.le_refl _
  | push _ _ _ ih => rw [Array.size_push]; omega

theorem Grows.read (a : Grows h s) {i : Nat} {b : Box} (e : h[i]? = some b) : s[i]? = some b := by
  induction a with
  | refl => exact e
  | push _ _ _ ih =>
    have lt := (Array.getElem?_eq_some_iff.mp ih).choose
    rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt),ih]

theorem Grows.preserves (a : Grows h s) : Preserves h s (fun _ => True) :=
  fun e _ => ⟨a.read e,fun _ _ => trivial⟩

theorem RepFor.keep (r : Rep h v p) (a : Grows h s) : Rep s v p :=
  r.move (live := fun _ => True) a.preserves trivial

theorem ManyFor.keep (r : Many h g ps) (a : Grows h s) : Many s g ps :=
  r.move (live := fun _ => True) a.preserves fun _ _ => trivial

variable {α β γ δ : Type} {R : Store → α → β → Prop} {Q : Store → γ → δ → Prop}

-- A is a proof parameter. Old addresses outside A belong to a
-- continuation. The machine cannot invent them from its instructions.
def Allowed (A : Nat → Prop) (p : Ptr) := ∀ i, p = some i → A i
def AllowedAll (A : Nat → Prop) (ps : List Ptr) := ∀ p ∈ ps, Allowed A p
structure Available (A : Nat → Prop) (h : Store) : Prop where
  fresh : ∀ i, h.size ≤ i → A i
  edges : ∀ {i : Nat} {b : Box}, h[i]? = some b → AllowedAll A b.children

variable {A : Nat → Prop} {B : β → Prop} {C : δ → Prop}

theorem AllowedAll.cons (x : Allowed A p) (xs : AllowedAll A ps) : AllowedAll A (p::ps) := by
  intro q hit
  rcases List.mem_cons.mp hit with rfl|mem
  · exact x
  · exact xs _ mem

theorem AllowedAll.slot (xs : AllowedAll A ps) (i : Nat) : Allowed A (ps[i]?.getD none) := by
  cases e : ps[i]? with
  | none => exact fun _ => nofun
  | some p => exact xs p (List.mem_of_getElem? e)

theorem Available.shrink (w : Available A s) (base : Available A h) {n}
    (lower : h.size ≤ n) : Available A (s.shrink n) := by
  constructor
  · intro i lt
    rw [Array.size_shrink] at lt
    by_cases l : n ≤ i
    · exact base.fresh i (Nat.le_trans lower l)
    · exact w.fresh i (by omega)
  · intro i b load
    have lt := (Array.getElem?_eq_some_iff.mp load).choose
    rw [Array.getElem?_eq_getElem lt,Array.getElem_shrink lt] at load
    exact w.edges ((Array.getElem?_eq_getElem _).trans load)

/-- Successful evaluation transports a postcondition along a heap transition.
The continuation receives exactly the intermediate heap and its invariant. -/
def Simulates {H : Type} (pre : H → Prop) (step : H → H → Prop)
    (h : H) (post : H → α → β → Prop) (x : E α) (y : E (β × H)) :=
  ∀ v, x = .ok v → pre h → ∃ p s, y = .ok (p,s) ∧ step h s ∧ post s v p

section
variable {H : Type} {pre : H → Prop} {step : H → H → Prop} {h : H}
    {post : H → α → β → Prop} {out : H → γ → δ → Prop}

theorem Simulates.ret {v : α} {p : β} (refl : step h h) (r : pre h → post h v p) :
    Simulates pre step h post (pure v) (.ok (p,h)) := by
  intro _ e w
  cases e
  exact ⟨_,_,rfl,refl,r w⟩

theorem Simulates.bind {x : E α} {y : E (β × H)} {f : α → E γ} {k : β × H → E (δ × H)}
    (a : Simulates pre step h post x y)
    (trans : ∀ {s t}, step h s → step s t → step h t)
    (next : ∀ {s v p}, step h s → post s v p →
      pre s ∧ Simulates pre step s out (f v) (k (p,s))) :
    Simulates pre step h out (x >>= f) (y >>= k) := by
  intro w e start
  obtain ⟨v,hit,ev⟩ := Yuta.Metatheory.bindOK.mp e
  obtain ⟨p,s,ok,grow,r⟩ := a v hit start
  obtain ⟨mid,b⟩ := next grow r
  obtain ⟨q,t,done,more,u⟩ := b w ev mid
  exact ⟨q,t,by rw [ok]; exact done,trans grow more,u⟩
end

/-- The proof parameters for evaluating a body. Observation only interprets
the base monad. Physical operations still run over the original array. -/
structure HeapModel (T : Type) (M : Type → Type) [Monad M] where
  valid : T → Prop
  allow : Nat → Prop
  pre : Array (BoxOf T) → Prop
  step : Array (BoxOf T) → Array (BoxOf T) → Prop
  refl : ∀ {h}, step h h
  trans : ∀ {h s z}, step h s → step s z → step h z
  edges : ∀ {h} {i : Nat} {b : BoxOf T}, pre h → h[i]? = some b → AllowedAll allow b.children
  observe : ∀ {α : Type}, M α → E α
  unit : ∀ {α : Type} (a : α), observe (pure a) = .ok a
  seq : ∀ {α β : Type} (x : M α) (k : α → M β),
    observe (x >>= k) = (observe x >>= fun a => observe (k a))

namespace HeapModel
variable {T : Type} {M : Type → Type} [Monad M] (w : HeapModel T M)
    {h s : Array (BoxOf T)} {v : WithBody T} {p : Ptr} {g : List (WithBody T)} {ps : List Ptr}
    {R : Array (BoxOf T) → α → β → Prop} {Q : Array (BoxOf T) → γ → δ → Prop}

abbrev Act (T : Type) (M : Type → Type) := StateT (Array (BoxOf T)) M

def Rel (B : β → Prop) (h : Array (BoxOf T))
    (R : Array (BoxOf T) → α → β → Prop) (x : E α) (y : Act T M β) :=
  Simulates w.pre w.step h (fun s v p => R s v p ∧ B p ∧ w.pre s) x (w.observe (y.run h))

variable {w}
theorem Rel.ret {x y} (r : R h x y) (a : B y) : w.Rel B h R (pure x) (pure y) := by
  change Simulates _ _ _ _ _ (w.observe (pure (y,h)))
  rw [w.unit]
  exact Simulates.ret w.refl fun start => ⟨r,a,start⟩

theorem Rel.bind {x : E α} {y : Act T M β} {f : α → E γ} {k : β → Act T M δ}
    (a : w.Rel B h R x y)
    (b : ∀ {s v p}, w.step h s → R s v p → B p → w.Rel C s Q (f v) (k p)) :
    w.Rel C h Q (x >>= f) (y >>= k) := by
  change Simulates _ _ _ _ _ (w.observe (y h >>= fun z => k z.1 z.2))
  rw [w.seq]
  exact Simulates.bind a w.trans fun grow r => ⟨r.2.2,b grow r.1 r.2.1⟩

theorem Rel.weaken {x y} {D : β → Prop} (r : w.Rel B h R x y) (le : ∀ p, B p → D p) :
    w.Rel D h R x y := by
  intro v e start
  obtain ⟨p,s,done,grow,rep,safe,final⟩ := r v e start
  exact ⟨p,s,done,grow,rep,le p safe,final⟩

/-- A subcomputation preserves the roots requested by its caller,
including all cells reached through captures. -/
def Framed (h : Array (BoxOf T)) (qs : List Ptr)
    (R : Array (BoxOf T) → α → β → Prop) (s : Array (BoxOf T)) (v : α) (p : β) :=
  R s v p ∧ Retains (· ∈ qs) h s

theorem Rel.frame {x y} (r : w.Rel B h R x y) {qs : List Ptr}
    (save : ∀ {s}, w.step h s → Retains (· ∈ qs) h s) :
    w.Rel B h (Framed h qs R) x y := by
  intro v e start
  obtain ⟨p,s,done,a,rep,safe,final⟩ := r v e start
  exact ⟨p,s,done,a,⟨rep,save a⟩,safe,final⟩

theorem allRoots {qs : List Ptr} (a : Preserves h s (fun _ => True)) :
    Retains (· ∈ qs) h s := ⟨_,fun _ _ => trivial,a⟩

/-- The next obligation is indexed by the actual pointer returned by
the previous argument. There is no quantification over unrelated slots. -/
def Arguments (w : HeapModel T M) (f : ι → E (WithBody T)) (k : ι → Act T M Ptr) :
    List ι → Array (BoxOf T) → List Ptr → Prop
  | [],_,_ => True
  | x::xs,h,qs => w.Rel (Allowed w.allow) h (Framed h qs fun s v p =>
      RepFor w.valid s v p ∧ Arguments w f k xs s (p::qs)) (f x) (k x)

-- Ordinary workers preserve all older cells, independently of demand.
theorem Arguments.ofPreserves {f : ι → E (WithBody T)} {k : ι → Act T M Ptr} {xs : List ι}
    (save : ∀ {h s}, w.step h s → Preserves h s (fun _ => True))
    (ev : ∀ {s}, w.step h s → ∀ c ∈ xs, w.Rel (Allowed w.allow) s (RepFor w.valid) (f c) (k c))
    (qs : List Ptr) : w.Arguments f k xs h qs := by
  induction xs generalizing h qs with
  | nil => trivial
  | cons x xs ih =>
    intro v e start
    obtain ⟨p,s,ok,a,r,d,post⟩ := ev w.refl x (by simp) v e start
    exact ⟨p,s,ok,a,⟨⟨r,ih (fun b c m => ev (w.trans a b) c (List.mem_cons_of_mem _ m)) _⟩,
      allRoots (save a)⟩,d,post⟩

theorem arguments {f : ι → E (WithBody T)} {k : ι → Act T M Ptr} {xs : List ι}
    (ev : w.Arguments f k xs h []) :
    w.Rel (AllowedAll w.allow) h (ManyFor w.valid) (xs.mapM f) (xs.mapM k) := by
  suffices loop : ∀ (vs : List (WithBody T)) (qs : List Ptr), w.Arguments f k xs h qs →
      ManyFor w.valid h vs.reverse qs.reverse → AllowedAll w.allow qs.reverse →
      w.Rel (AllowedAll w.allow) h (ManyFor w.valid) (List.mapM.loop f xs vs) (List.mapM.loop k xs qs) from
    loop [] [] ev .nil (by simp [AllowedAll])
  clear ev
  induction xs generalizing h with
  | nil => exact fun _ _ _ acc ds => .ret acc ds
  | cons x xs ih =>
    intro vs qs ev acc ds
    rw [List.mapM.loop,List.mapM.loop]
    rw [Arguments] at ev
    refine ev.bind fun {s v p} _ result d => ?_
    obtain ⟨⟨r,next⟩,kept⟩ := result
    apply ih _ _ next
    · rw [List.reverse_cons,List.reverse_cons]
      have snoc {as bs} (e : ManyFor w.valid s as bs) :
          ManyFor w.valid s (as ++ [v]) (bs ++ [p]) := by
        induction e using ManyFor.rec (motive_1 := fun _ _ _ => True) with
        | nil => exact .cons r .nil
        | cons x _ _ rest => exact .cons x rest
        | _ => trivial
      exact snoc (kept.many (fun _ m => List.mem_reverse.mp m) acc)
    · intro q m
      simp only [List.reverse_cons,List.mem_append,List.mem_singleton] at m
      exact m.elim (ds q) (fun e => e.symm ▸ d)

theorem argumentsOfPreserves {f : ι → E (WithBody T)} {k : ι → Act T M Ptr} {xs : List ι}
    (save : ∀ {h s}, w.step h s → Preserves h s (fun _ => True))
    (ev : ∀ {s}, w.step h s → ∀ c ∈ xs, w.Rel (Allowed w.allow) s (RepFor w.valid) (f c) (k c)) :
    w.Rel (AllowedAll w.allow) h (ManyFor w.valid) (xs.mapM f) (xs.mapM k) :=
  arguments (Arguments.ofPreserves save ev [])

def Calls (w : HeapModel T M) (call : WithBody T → WithBody T → E (WithBody T))
    (k : Ptr → Ptr → Act T M Ptr) :=
  ∀ {s f p x q}, RepFor w.valid s f p → RepFor w.valid s x q → Allowed w.allow q →
    w.Rel (Allowed w.allow) s (RepFor w.valid) (call f x) (k p q)

theorem application {f x : E (WithBody T)} {k l : Act T M Ptr} {call invoke}
    (app : w.Calls call invoke)
    (fn : w.Rel (Allowed w.allow) h (RepFor w.valid) f k)
    (arg : ∀ {s v p}, w.step h s → RepFor w.valid s v p →
      w.Rel (Allowed w.allow) s (Framed s [p] (RepFor w.valid)) x l) :
    w.Rel (Allowed w.allow) h (RepFor w.valid)
      (f >>= fun a => x >>= call a) (k >>= fun p => l >>= invoke p) :=
  fn.bind fun a r _ => (arg a r).bind fun _ v d =>
    app (v.2.one (by simp) r) v.1 d

theorem calls {go : List (WithBody T) → T → E (WithBody T)} {k : List Ptr → T → Act T M Ptr}
    (read : Ptr → Act T M (Option (BoxOf T)))
    (null : ∀ s, read none s = pure (none,s))
    (load : ∀ {s : Array (BoxOf T)} {i : Nat} {b}, s[i]? = some b → read (some i) s = pure (some b,s))
    (ev : ∀ {s g ps}, ManyFor w.valid s g ps → AllowedAll w.allow ps → ∀ c, w.valid c →
      w.Rel (Allowed w.allow) s (RepFor w.valid) (go g c) (k ps c)) :
    w.Calls (enter go) (applyWith read k) := by
  intro s f p x q fn arg d
  have idle : w.Rel (Allowed w.allow) s (RepFor w.valid) (pure .absent) (pure none) :=
    .ret .absent (fun _ => nofun)
  unfold Rel applyWith
  rw [StateT.run_bind,w.seq]
  unfold StateT.run
  cases fn with
  | absent => rw [null,w.unit]; exact idle
  | fn e valid m =>
    rw [load e,w.unit]
    exact fun _ eq start => ev (.cons arg m) (AllowedAll.cons d (w.edges start e)) _ valid _ eq start
  | pair e | node e => rw [load e,w.unit]; exact idle

end HeapModel

def referenceModel (A : Nat → Prop) : HeapModel Code E where
  valid := fun _ => True
  allow := A
  pre := Available A
  step := Grows
  refl := .refl
  trans := Grows.trans
  edges := fun h => h.edges
  observe := id
  unit := fun _ => rfl
  seq := fun _ _ => rfl

theorem growFrame {A : Nat → Prop} {h s : Store} {qs : List Ptr}
    (a : (referenceModel A).step h s) : Retains (· ∈ qs) h s :=
  HeapModel.allRoots (Grows.preserves a)

def Sim (A : Nat → Prop) (B : β → Prop) (h : Store)
    (R : Store → α → β → Prop) (x : E α) (y : Run β) :=
  Simulates (Available A) Grows h (fun s v p => R s v p ∧ B p ∧ Available A s) x (y.run h)

-- Old results must come from the projected slot. Fresh allocations
-- require no information about earlier slots. The comparison is erased.
def TracksOn (old : Nat → Prop) (ps : List Ptr) (root : Root) (p : Ptr) :=
  ∀ z, p = some z → old z → match root with
    | .slot i => ps[i]?.getD none = some z
    | .fresh => False
    | .unknown => True

abbrev Tracks (h : Store) := TracksOn (· < h.size)

theorem TracksOn.put {old : Nat → Prop} {q : Ptr} {x e : Root}
    (arg : TracksOn old ps x q) (body : TracksOn old (q::ps) e p) :
    TracksOn old ps (x.put e) p := by
  intro z hit lt
  have old := body z hit lt
  cases e with
  | slot i =>
    cases i with
    | zero => exact arg z old lt
    | succ i => exact old
  | fresh | unknown => exact old

theorem Tracks.put {q : Ptr} {x e : Root} (grow : Grows h s)
    (arg : Tracks h ps x q) (body : Tracks s (q::ps) e p) :
    Tracks h ps (x.put e) p :=
  TracksOn.put arg (fun z hit lt => body z hit (Nat.lt_of_lt_of_le lt grow.size))

-- An erased argument evaluates to none, so the same implication holds
-- even if the redex has omitted its code.
def Produced (A : Nat → Prop) (h : Store) (ps : List Ptr) (c : Code) (p : Ptr) :=
  Allowed A p ∧ ∀ {d σ live t}, c = .absent ∨ Emits d σ live t c → Tracks h ps (Root.of t) p

theorem Sim.weaken {x y} {T : β → Prop} (r : Sim A B h R x y) (le : ∀ p, B p → T p) :
    Sim A T h R x y := by
  exact HeapModel.Rel.weaken (w := referenceModel A) r le

theorem Sim.unknown {x y} {c : Code} (ne : c ≠ .absent)
    (opaqueRoot : ∀ {d σ live t}, Emits d σ live t c → Root.of t = .unknown)
    (r : Sim A (Allowed A) h Rep x y) : Sim A (Produced A h ps c) h Rep x y := by
  apply r.weaken
  rintro p d
  refine ⟨d,?_⟩
  rintro _ _ _ _ (abs|e)
  · contradiction
  · rw [opaqueRoot e]; exact fun _ _ _ => trivial

theorem Sim.ret {x y} (r : R h x y) (a : B y) : Sim A B h R (pure x) (pure y) := by
  exact HeapModel.Rel.ret (w := referenceModel A) r a

theorem Sim.bind {x : E α} {y : Run β} {f : α → E γ} {k : β → Run δ}
    (a : Sim A B h R x y)
    (b : ∀ {s v p}, Grows h s → R s v p → B p → Sim A C s Q (f v) (k p)) :
    Sim A C h Q (x >>= f) (y >>= k) := by
  exact HeapModel.Rel.bind (w := referenceModel A) a b

-- Constructor premises refer only to values already available. Use the
-- same proof whether the destination is fresh or a consumed address.
section
variable {T : Type} {valid : T → Prop} {h s : Array (BoxOf T)} {v : WithBody T}

inductive ShellFor (valid : T → Prop) (h : Array (BoxOf T)) : WithBody T → BoxOf T → Prop where
  | fn {g : List (WithBody T)} {ps : List Ptr} : valid body → ManyFor valid h g ps → ShellFor valid h (.fn g body) (.fn ps body)
  | node {ps : List Ptr} : ManyFor valid h xs ps → ShellFor valid h (.node k j xs) (.node k j ps)
  | pair {p : Ptr} : RepFor valid h x p → RepFor valid h y q → ShellFor valid h (.pair l r x y) (.pair l r p q)

theorem ShellFor.bound {b} (r : ShellFor valid h v b) : Below b.children h.size := by
  cases r with
  | fn _ xs | node xs => exact xs.bound
  | pair x y => simp [Below,BoxOf.children,x.bound,y.bound]

theorem ShellFor.place {b} {i : Nat} (r : ShellFor valid h v b) (load : s[i]? = some b)
    (a : Preserves h s live) (children : ∀ p ∈ b.children, live p) : RepFor valid s v (some i) := by
  cases r with
  | fn ok xs => exact .fn load ok (xs.move a children)
  | node xs => exact .node load (xs.move a children)
  | pair x y => exact .pair load (x.move a (children _ (by simp [BoxOf.children])))
                          (y.move a (children _ (by simp [BoxOf.children])))

/-- A write needs a frame for the children, even if its destination
is not preserved. The model separately records the permitted transition. -/
theorem HeapModel.place {M : Type → Type} [Monad M] {w : HeapModel T M}
    {b : BoxOf T} {i : Nat} {run : HeapModel.Act T M Ptr} {out : Ptr → Prop}
    {R : Array (BoxOf T) → WithBody T → Ptr → Prop}
    (shell : ShellFor w.valid h v b) (load : s[i]? = some b)
    (frame : Preserves h s live) (children : ∀ p ∈ b.children, live p)
    (write : w.observe (run h) = .ok (some i,s)) (step : w.step h s)
    (post : w.pre h → RepFor w.valid s v (some i) → R s v (some i) ∧ out (some i) ∧ w.pre s) :
    w.Rel out h R (pure v) run := by
  intro _ e start
  cases e
  exact ⟨_,_,write,step,post start (shell.place load frame children)⟩
end

abbrev Shell := ShellFor (fun _ : Code => True)

theorem Available.push {b : Box} (w : Available A h) (args : AllowedAll A b.children) :
    Available A (h.push b) := by
  constructor
  · intro i le
    rw [Array.size_push] at le
    exact w.fresh i (Nat.le_of_succ_le le)
  · intro i box read
    rw [Array.getElem?_push] at read
    split at read
    · cases read; exact args
    · exact w.edges read

theorem Sim.saved {start : Store} {c : Code} (growFrom : Grows start h) {b : Box} {x : Value}
    (r : Shell h x b) (args : AllowedAll A b.children) :
    Sim A (Produced A start ps c) h Rep (pure x) (save b) := by
  have grow : Grows h (h.push b) := .push .refl b r.bound
  refine HeapModel.place (w := referenceModel A) (run := save b) (live := fun _ => True)
    (s := h.push b) (i := h.size) r (by simp) grow.preserves (fun _ _ => trivial) rfl grow ?_
  intro w rep
  refine ⟨rep,⟨fun i eq => by cases eq; exact w.fresh _ (Nat.le_refl _),
    fun _ i eq lt => by cases eq; exact (Nat.not_lt.mpr growFrom.size lt).elim⟩,w.push args⟩

theorem Sim.loaded {i : Nat} {b : Box} {x : E α} {k : Option Box → Run β}
    (e : h[i]? = some b) (r : AllowedAll A b.children → Sim A B h R x (k (some b))) :
    Sim A B h R x (load (some i) >>= k) := by
  intro w eq start
  obtain ⟨p,s,step,more,rep,out,final⟩ := r (start.edges e) w eq start
  have l : (load (some i)).run h = .ok (some b,h) := by simp [StateT.run,load,e]
  exact ⟨p,s,by rw [StateT.run_bind,l]; exact step,more,rep,out,final⟩

abbrev Calls (A : Nat → Prop) := (referenceModel A).Calls

theorem calls {go : List Value → Code → E Value} {k : List Ptr → Code → Run Ptr}
    (ih : ∀ {s g ps}, Many s g ps → AllowedAll A ps → ∀ c,
      Sim A (Allowed A) s Rep (go g c) (k ps c)) :
    Calls A (enter go) (applyFn k) :=
  fun fn arg d => HeapModel.calls (w := referenceModel A) (go := go) (k := k) load (fun _ => rfl)
    (fun hit => by simp [load,hit]; rfl) (fun m d c _ => ih m d c) fn arg d

theorem afterArgs_borrow (bits : List Bool) (t : Expr) :
    afterArgs (parameters false bits) t = Root.after (Root.arity bits) t := by
  induction bits generalizing t with
  | nil => rfl
  | cons b bs ih =>
    cases t <;> try rfl
    rename_i e
    cases b
    · exact congrArg Root.unknown.put (ih e)
    · cases e <;> try rfl
      exact congrArg Root.unknown.put (congrArg Root.unknown.put (ih _))


namespace Closure.IssuedRun.Route
abbrev Subst := Root → Root

/-- Push a caller-relative argument. A captured slot of the argument must
not be substituted again by any of the earlier binders. -/
def push (σ : Subst) (x : Root) : Subst
  | .slot 0 => x.put (.slot 0)
  | r => σ (x.put r)

theorem push_id (x : Root) : push id x = x.put := by
  funext r
  cases r with
  | slot i => cases i <;> rfl
  | _ => rfl

-- A field is borrowed. Re-entering it yields its caller-relative IH.
private def supply (_ x : Root × Root) : StateM Subst (Root × Root) := do
  modify fun σ => push σ x.1
  return (.unknown,.unknown)

private def recur (x : Root × Root) : StateM Subst (Root × Root) :=
  pure (x.2,.unknown)

def substitute (σ : Subst) (xs : List (Root × Bool)) : Subst :=
  (Val.feed supply recur (.unknown,.unknown)
    (xs.map fun x => ((.unknown,x.1),x.2))).run σ |>.2

@[simp] theorem substitute_nil (σ : Subst) : substitute σ [] = σ := rfl

theorem substitute_cons (σ : Subst) (r : Root) (b : Bool) (xs : List (Root × Bool)) :
    substitute σ ((r,b)::xs) =
      substitute (if b then push (push σ .unknown) r else push σ .unknown) xs := by
  cases b <;> rfl

variable {old : Nat → Prop} {ps qs : List Ptr} {σ : Subst}

/-- A simultaneous substitution relates the arm's binders to the caller. -/
def Sound (old : Nat → Prop) (ps qs : List Ptr) (σ : Subst) : Prop :=
  ∀ {r p}, TracksOn old qs r p → TracksOn old ps (σ r) p

theorem Sound.pushArg {r p} (ok : Sound old ps qs σ) (arg : TracksOn old ps r p) :
    Sound old ps (p::qs) (push σ r) := by
  intro x y src
  cases x with
  | slot i =>
    cases i with
    | zero =>
      intro z e lt
      exact arg z (src z e lt) lt
    | succ j => exact ok (r := .slot j) src
  | fresh => exact ok (r := .fresh) src
  | unknown => exact ok (r := .unknown) src

/-- The pointer stack is a proof index only. No list of origins is built
by the physical worker. -/
inductive Supplied (old : Nat → Prop) (ps : List Ptr) :
    List Ptr → List (Root × Bool) → List Ptr → Prop where
  | nil {qs : List Ptr} : Supplied old ps qs [] qs
  | fieldOnly {qs : List Ptr} {p xs out r} : Supplied old ps (p::qs) xs out →
      Supplied old ps qs ((r,false)::xs) out
  | recursive {qs : List Ptr} {p q xs out r} : TracksOn old ps r q → Supplied old ps (q::p::qs) xs out →
      Supplied old ps qs ((r,true)::xs) out

theorem Supplied.sound {xs out} (args : Supplied old ps qs xs out)
    (ok : Sound old ps qs σ) : Sound old ps out (substitute σ xs) := by
  induction args generalizing σ with
  | nil => exact ok
  | fieldOnly _ ih =>
    rw [substitute_cons]
    exact ih (ok.pushArg (r := .unknown) (fun _ _ _ => trivial))
  | recursive arg _ ih =>
    rw [substitute_cons]
    exact ih (Sound.pushArg (ok.pushArg (r := .unknown) (fun _ _ _ => trivial)) arg)

/-- Each push by a closed root reduces to ordinary one-variable
substitution. Captured slots are the reason this needs a hypothesis. -/
theorem push_fixed {x : Root} (fixed : σ x = x) : push σ x = σ ∘ x.put := by
  funext r
  cases r with
  | slot i => cases i <;> first | exact fixed.symm | rfl
  | _ => rfl

/-- The previous all-fresh and all-borrowed schedules are two instances
of the very same fold. This also covers ordinary, non-recursive fields. -/
theorem uniform (grant : Bool) (bits : List Bool) (r : Root) :
    substitute id (bits.map fun b => (argRoot grant,b)) r =
      (parameters grant bits).foldr (fun flag => (argRoot flag).put) r := by
  suffices ∀ σ : Subst, σ .fresh = .fresh → σ .unknown = .unknown →
      substitute σ (bits.map fun b => (argRoot grant,b)) r =
        σ ((parameters grant bits).foldr (fun flag => (argRoot flag).put) r) from
    this id rfl rfl
  induction bits with
  | nil => intros; rfl
  | cons b bs ih =>
    intro τ fresh unknown
    cases b
    · simp only [List.map_cons,substitute_cons,Bool.false_eq_true,ite_false,parameters,List.foldr_cons]
      rw [ih (push τ .unknown) fresh unknown,push_fixed unknown]; rfl
    · have fixed : push τ .unknown (argRoot grant) = argRoot grant := by
        cases grant <;> assumption
      simp only [List.map_cons,substitute_cons,ite_true,parameters,List.foldr_cons]
      rw [ih (push (push τ .unknown) (argRoot grant)) fresh unknown,push_fixed fixed,push_fixed unknown]; rfl

/-- A returned IH may be any child. The right suffix counts only
binders, so the child can point to a slot of the original caller. -/
theorem selected (before after : List (Root × Bool)) (r : Root) :
    substitute id (before ++ (r,true)::after) (.slot (Root.arity (after.map Prod.snd))) = r := by
  have shift (xs : List (Root × Bool)) (σ : Subst) (i : Nat) :
      substitute σ xs (.slot (i + Root.arity (xs.map Prod.snd))) = σ (.slot i) := by
    induction xs generalizing σ i with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨x,b⟩ := a
      rw [substitute_cons,List.map_cons,Root.arity]
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,eq_self]
      · rw [show i + (Root.arity (xs.map Prod.snd) + 1) = i+1 + Root.arity (xs.map Prod.snd) by omega,ih]
        rfl
      · rw [show i + (Root.arity (xs.map Prod.snd) + 1 + 1) = i+2 + Root.arity (xs.map Prod.snd) by omega,ih]
        rfl
  generalize (id : Subst) = τ
  induction before generalizing τ with
  | nil =>
    rw [List.nil_append,substitute_cons,← Nat.zero_add (Root.arity _),shift]
    rfl
  | cons a xs ih =>
    obtain ⟨x,b⟩ := a
    rw [List.cons_append,substitute_cons,ih]

private theorem pad (old : Nat → Prop) (ps qs : List Ptr) (xs : List (Root × Bool)) :
    ∃ out, Supplied old ps qs xs out := by
  induction xs generalizing qs with
  | nil => exact ⟨_,.nil⟩
  | cons x xs ih =>
    obtain ⟨r,b⟩ := x
    cases b
    · obtain ⟨_,h⟩ := ih (none::qs)
      exact ⟨_,.fieldOnly h⟩
    · obtain ⟨_,h⟩ := ih (none::none::qs)
      exact ⟨_,.recursive (q := none) (fun _ => nofun) h⟩

end Closure.IssuedRun.Route
open Closure.IssuedRun.Route

namespace HeapModel
variable {T : Type} {M : Type → Type} [Monad M] {w : HeapModel T M}
    {h : Array (BoxOf T)} {v : WithBody T} {p : Ptr} {g : List (WithBody T)} {ps : List Ptr}
    {call : WithBody T → WithBody T → E (WithBody T)} {invoke : Ptr → Ptr → Act T M Ptr}
    {start : Nat → Prop} {root : Root} {stack : List Ptr}

-- One frame per application. Only recursive rows reread the head.
def pending : List (Root × Bool) → List Ptr → List (List Ptr)
  | (_,false)::rs,_::ps => ps :: pending rs ps
  | (_,true)::rs,p::ps => (p::ps) :: ps :: pending rs ps
  | _,_ => []

def FramedCalls (w : HeapModel T M) (call : WithBody T → WithBody T → E (WithBody T))
    (k : Ptr → Ptr → Act T M Ptr) :=
  ∀ {s f p x q}, RepFor w.valid s f p → RepFor w.valid s x q → Allowed w.allow q →
    ∀ qs, w.Rel (Allowed w.allow) s (Framed s qs (RepFor w.valid)) (call f x) (k p q)

/-- The guard records the caller’s invariant when handing a partial function
to a recursive field. Ordinary growth needs no extra evidence.
Until saturation a lambda is fresh, so missing arguments can be
padded with erased pointers. At saturation we use the actual stack. -/
def Ready (w : HeapModel T M) (start : Nat → Prop) (call : WithBody T → WithBody T → E (WithBody T))
    (invoke : Ptr → Ptr → Act T M Ptr)
    (guard : Array (BoxOf T) → Ptr → List Ptr → Prop) (root : Root) :
    Nat → List Ptr → List (List Ptr) → Array (BoxOf T) → WithBody T → Ptr → Prop
  | 0,qs,_,h,v,p => RepFor w.valid h v p ∧ TracksOn start qs root p
  | k+1,qs,needs,h,v,p => (RepFor w.valid h v p ∧ (∀ out, TracksOn start out root p) ∧ guard h p (needs.headD [])) ∧
      ∀ {s x q}, w.step h s → Retains (· ∈ [p]) h s → RepFor w.valid s x q → Allowed w.allow q →
        w.Rel (Allowed w.allow) s (Framed s (needs.headD []) (Ready w start call invoke guard root k (q::qs) needs.tail)) (call v x) (invoke p q)

theorem Ready.any (app : w.FramedCalls call invoke) (k) (needs) (r : RepFor w.valid h v p) :
    Ready w start call invoke (fun _ _ _ => True) .unknown k stack needs h v p := by
  induction k generalizing h v p stack needs with
  | zero => exact ⟨r,fun _ _ _ => trivial⟩
  | succ k ih =>
    refine ⟨⟨r,fun _ _ _ _ => trivial,trivial⟩,?_⟩
    intro s x q a hold arg d y e startOk
    obtain ⟨_,_,step,more,rep,ds,world⟩ := app (hold.one (by simp) r) arg d (needs.headD []) y e startOk
    exact ⟨_,_,step,more,⟨ih _ rep.1,rep.2⟩,ds,world⟩

private theorem feedStack {again rec} {env : List Ptr}
    {guard : Array (BoxOf T) → Ptr → List Ptr → Prop} (rows : List (Root × Bool))
    (next : ∀ {s v p r}, w.step h s → RepFor w.valid s v p → (v,r,true) ∈ g.zip rows →
      ∀ fp qs, guard s fp qs →
      w.Rel (fun q => Allowed w.allow q ∧ TracksOn start env r q) s (Framed s (fp::qs) (RepFor w.valid)) (again v) (rec p))
    (args : ManyFor w.valid h g ps) (ds : AllowedAll w.allow ps)
    (fn : Ready w start call invoke guard root (Root.arity (rows.map Prod.snd)) stack (pending rows ps) h v p)
    (d : Allowed w.allow p) :
    w.Rel (fun p => Allowed w.allow p ∧ ∃ out, Supplied start env stack rows out ∧ TracksOn start out root p) h (RepFor w.valid)
      (feed call again v (g.zip (rows.map Prod.snd)))
      (feed invoke rec p (ps.zip (rows.map Prod.snd))) := by
  induction rows generalizing h g ps v p stack with
  | nil =>
    change RepFor w.valid h v p ∧ TracksOn start stack root p at fn
    cases args <;> exact Rel.ret fn.1 ⟨d,_,.nil,fn.2⟩
  | cons row rows ih =>
    obtain ⟨r,b⟩ := row
    simp only [List.map_cons,Root.arity] at fn
    cases args with
    | nil =>
      obtain ⟨out,ok⟩ := pad start env stack ((r,b)::rows)
      exact Rel.ret fn.1.1 ⟨d,out,ok,fn.1.2.1 out⟩
    | cons x xs =>
      simp only [List.map_cons,List.zip_cons_cons,feed]
      have head := ds _ (List.mem_cons_self ..)
      have tail : AllowedAll w.allow _ := fun i mem => ds i (List.mem_cons_of_mem _ mem)
      refine (fn.2 w.refl Retains.refl x head).bind fun {_ _ fp} a f df => ?_
      cases b with
      | false =>
        simp only [pending,List.headD,List.tail_cons] at f
        refine (ih (fun e r hit => next (w.trans a e) r (List.mem_cons_of_mem _ hit)) (f.2.many (fun _ m => m) xs) tail f.1 df).weaken ?_
        rintro _ ⟨u,_,ok,tr⟩
        exact ⟨u,_,.fieldOnly ok,tr⟩
      | true =>
        simp only [pending,List.headD,List.tail_cons] at f
        rename_i _ tailP _ _
        have first := f.2.one (List.mem_cons_self ..) x
        have rest := f.2.many (fun _ m => List.mem_cons_of_mem _ m) xs
        refine (next (r := r) a first (List.mem_cons_self ..) fp tailP f.1.1.2.2).bind fun b r dr => ?_
        have hold := r.2.restrict (roots := (· ∈ [fp])) (by simp)
        refine (f.1.2 b hold r.1 dr.1).bind fun c y dy => ?_
        simp only [List.headD,List.tail_cons] at y
        have kept := r.2.many (fun _ m => List.mem_cons_of_mem _ m) rest
        have grow := w.trans a (w.trans b c)
        refine (ih (fun e r hit => next (w.trans grow e) r (List.mem_cons_of_mem _ hit))
          (y.2.many (fun _ m => m) kept) tail y.1 dy).weaken ?_
        rintro _ ⟨u,_,ok,tr⟩
        exact ⟨u,_,.recursive dr.2 ok,tr⟩

/-- Discharge all supplied binders at the model boundary. The client
sees only the result in the original caller's environment. -/
theorem feedReady {again rec} {env : List Ptr}
    {guard : Array (BoxOf T) → Ptr → List Ptr → Prop} (rows : List (Root × Bool))
    (next : ∀ {s v p r}, w.step h s → RepFor w.valid s v p → (v,r,true) ∈ g.zip rows →
      ∀ fp qs, guard s fp qs →
      w.Rel (fun q => Allowed w.allow q ∧ TracksOn start env r q) s (Framed s (fp::qs) (RepFor w.valid)) (again v) (rec p))
    (args : ManyFor w.valid h g ps) (ds : AllowedAll w.allow ps)
    (fn : Ready w start call invoke guard root (Root.arity (rows.map Prod.snd)) env (pending rows ps) h v p)
    (d : Allowed w.allow p) :
    w.Rel (fun p => Allowed w.allow p ∧ TracksOn start env (substitute id rows root) p) h (RepFor w.valid)
      (feed call again v (g.zip (rows.map Prod.snd)))
      (feed invoke rec p (ps.zip (rows.map Prod.snd))) := by
  refine (feedStack rows next args ds fn d).weaken ?_
  rintro _ ⟨allow,_,sup,tr⟩
  exact ⟨allow,sup.sound (σ := id) (fun e => e) tr⟩

/-- Ordinary evaluation forgets provenance. The stronger theorem still
checks every argument and recursive application, including partial arms. -/
theorem feedSim {call again k rec}
    (app : w.FramedCalls call k)
    (next : ∀ {s v p}, w.step h s → RepFor w.valid s v p → ∀ qs,
      w.Rel (Allowed w.allow) s (Framed s qs (RepFor w.valid)) (again v) (rec p))
    (args : ManyFor w.valid h g ps) (ds : AllowedAll w.allow ps) (bits : List Bool)
    (fn : RepFor w.valid h v p) (d : Allowed w.allow p) :
    w.Rel (Allowed w.allow) h (RepFor w.valid) (feed call again v (g.zip bits)) (feed k rec p (ps.zip bits)) := by
  have sim := feedReady (start := fun _ => False) (env := [])
    (bits.map fun b => (Root.unknown,b))
    (fun a r _ fp qs _ => (next a r (fp::qs)).weaken fun _ d => ⟨d,fun _ _ => False.elim⟩) args ds (Ready.any app _ _ fn) d
  simpa [Function.comp_def] using sim.weaken (D := Allowed w.allow) (fun _ out => out.1)

end HeapModel

-- Keep the exact capture vector across argument evaluation. Merely
-- knowing that a closure represents the same logical value is weaker.
private theorem Sim.afterSave {B : Ptr → Prop} {b : Box} {x : E Value} {k : Ptr → Run Ptr}
    (bound : Below b.children h.size) (args : AllowedAll A b.children)
    (rest : Sim A B (h.push b) Rep x (k (some h.size))) :
    Sim A B h Rep x (save b >>= k) := by
  intro v e w
  obtain ⟨p,s,step,grow,rep,out,world⟩ := rest v e (w.push args)
  exact ⟨p,s,by rw [StateT.run_bind]; exact step,
    (Grows.push .refl b bound).trans grow,rep,out,world⟩

private theorem Produced.beta {arg body : Code} {q : Ptr}
    (grow : Grows h s) (later : Grows s z)
    (x : Produced A s ps arg q) (r : Produced A z (q::ps) body p) :
    Produced A h ps (.call (.fn body) arg) p := by
  refine ⟨r.1,?_⟩
  rintro d σ live _ (bad|e)
  · contradiction
  generalize eq : Code.call (.fn body) arg = c at e
  cases e <;> try contradiction
  case slot => split at eq <;> contradiction
  case app no _ _ _ => rw [Root.opaque no]; exact fun _ _ _ => trivial
  case redex be ae =>
    cases eq
    rw [Root.beta]
    refine Tracks.put (grow.trans later) ?_ (r.2 (.inr be))
    intro i hit lt
    refine x.2 (d := d) (σ := σ) (live := live) ?_ i hit (Nat.lt_of_lt_of_le lt grow.size)
    split <;> first | exact .inr ae | exact .inl rfl

-- The single evaluation induction. Both recursive entry points share
-- the same hypothesis, also when feed recursively calls the eliminator.
theorem joint (n : Nat) :
    (∀ {h g ps}, Many h g ps → AllowedAll A ps → ∀ c, Sim A (Produced A h ps c) h Rep (evalAt n g c) (eval n ps c)) ∧
    (∀ {h g ps}, Many h g ps → AllowedAll A ps → ∀ rs bs, ∀ {v p}, Rep h v p →
      Sim A (Allowed A) h Rep (dispatchAt n g rs bs v) (dispatch n ps rs bs p)) := by
  induction n with
  | zero =>
    constructor
    · intro h g ps r _ c v e; rw [evalAt,evalWith.eq_def] at e; contradiction
    · intro h g ps r _ rs bs x p d v e; rw [dispatchAt,dispatchWith.eq_def] at e; contradiction
  | succ n ih =>
    have go : ∀ {h g ps}, Many h g ps → AllowedAll A ps → ∀ c,
        Sim A (Allowed A) h Rep (evalAt n g c) (eval n ps c) :=
      fun r ds c => (ih.1 r ds c).weaken fun _ p => p.1
    have app : Calls A (enter (evalAt n)) (applyFn (eval n)) := calls go
    constructor
    · intro h g ps r ds c
      rw [evalAt,evalWith.eq_def,eval.eq_def]
      cases c with
      | slot i =>
        refine Sim.ret (r.slot i) ⟨ds.slot i,?_⟩
        rintro d σ live _ (bad|e)
        · contradiction
        generalize eq : Code.slot i = c at e
        cases e <;> try contradiction
        split at eq <;> cases eq
        exact fun _ hit _ => hit
      | absent => exact Sim.ret RepFor.absent ⟨(fun _ => nofun),fun _ _ => nofun⟩
      | fn b => exact Sim.saved .refl (.fn trivial r) ds
      | node k j xs =>
        refine (HeapModel.argumentsOfPreserves (w := referenceModel A) (f := evalAt n g) (k := eval n ps)
          (xs := xs) (h := h) Grows.preserves (fun a c _ => go (r.keep a) ds c)).bind fun a m dm => ?_
        exact Sim.saved a (.node m) dm
      | pair l r' x y =>
        refine (go r ds x).bind fun a u du => ?_
        refine (go (r.keep a) ds y).bind fun b v dv => ?_
        exact Sim.saved (a.trans b) (.pair (u.keep b) v) (by simp [AllowedAll,BoxOf.children,du,dv])
      | call f x =>
        by_cases fn : ∃ body, f = .fn body
        · obtain ⟨body,rfl⟩ := fn
          cases n with
          | zero => intro _ e; contradiction
          | succ n =>
            change Sim _ _ _ Rep
              (evalAt (n+1) g x >>= fun v => evalAt (n+1) (v::g) body)
              (save (.fn ps body) >>= fun p =>
                eval (n+1) ps x >>= fun q => applyFn (eval (n+1)) p q)
            let mid := h.push (.fn ps body)
            have add : Grows h mid := .push .refl _ r.bound
            apply Sim.afterSave (b := .fn ps body) r.bound ds
            refine (ih.1 (r.keep add) ds x).bind fun later arg dx => ?_
            have read := later.read (i := h.size) (b := .fn ps body) (by simp [mid])
            exact Sim.loaded read fun _ =>
              (ih.1 (.cons arg (r.keep (add.trans later))) (ds.cons dx.1) body).weaken
                (fun _ => Produced.beta add later dx)
        · apply Sim.unknown (by nofun)
          · intro _ _ _ _ e
            generalize eq : Code.call f x = c at e
            cases e <;> try contradiction
            case slot => split at eq <;> contradiction
            case redex => cases eq; exact (fn ⟨_,rfl⟩).elim
            case app no _ _ _ => exact Root.opaque no
          exact HeapModel.application (w := referenceModel A) app (go r ds f)
            fun a _ => HeapModel.Rel.frame (w := referenceModel A) (go (r.keep a) ds x) growFrame
      | elim rs bs x =>
        apply Sim.unknown (by nofun)
        · intro _ _ _ _ e
          generalize eq : Code.elim rs bs x = c at e
          cases e <;> first | contradiction | rfl | split at eq <;> contradiction
        exact (go r ds x).bind fun a u _ => ih.2 (r.keep a) ds rs bs u
      | split x body =>
        apply Sim.unknown (by nofun)
        · intro _ _ _ _ e
          generalize eq : Code.split x body = c at e
          cases e <;> first | contradiction | rfl | split at eq <;> contradiction
        refine (go r ds x).bind fun a u _ => ?_
        cases u with
        | absent => exact Sim.ret RepFor.absent (fun _ => nofun)
        | fn e _ _ | node e _ => exact Sim.loaded e fun _ => (Sim.ret RepFor.absent (fun _ => nofun))
        | pair e u v =>
          refine Sim.loaded e fun edges => ?_
          exact go (.cons v (.cons u (r.keep a))) (AllowedAll.cons (edges _ (by simp [BoxOf.children]))
               (AllowedAll.cons (edges _ (by simp [BoxOf.children])) ds)) body
    · intro h g ps r ds rs bs v p val
      rw [dispatchAt,dispatchWith.eq_def,dispatch.eq_def]
      cases val with
      | absent => exact Sim.ret RepFor.absent (fun _ => nofun)
      | fn e _ _ | pair e _ _ => exact Sim.loaded e fun _ => (Sim.ret RepFor.absent (fun _ => nofun))
      | @node i xs qs k j e m =>
        refine Sim.loaded e fun edges => ?_
        simp only [withArm,Eval.select]
        cases rs[j]? with
        | none => exact Sim.ret RepFor.absent (fun _ => nofun)
        | some bits =>
          cases bs[j]? with
          | none => exact Sim.ret RepFor.absent (fun _ => nofun)
          | some arm =>
            exact (go r ds arm).bind fun a f df =>
              HeapModel.feedSim (w := referenceModel A)
                (fun f x d _ => HeapModel.Rel.frame (w := referenceModel A) (app f x d) growFrame)
                (fun b x _ => HeapModel.Rel.frame (w := referenceModel A)
                  (ih.2 (r.keep (a.trans b)) ds rs bs x) growFrame) (m.keep a) edges bits f df

section
variable {B : Ptr → Prop} {n : Nat}

abbrev under := Root.under

private theorem readyEval {d σ l t c} {start : Nat → Prop} (before : ∀ i, start i → i < h.size) (m : Many h g ps) (ds : AllowedAll A ps)
    (em : Emits d σ l t c) (k : Nat) (needs : List (List Ptr)) :
    Sim A (Allowed A) h (HeapModel.Ready (referenceModel A) start (enter (evalAt n)) (applyFn (eval n)) (fun _ _ _ => True) (under k t) k ps needs) (evalAt n g c) (eval n ps c) := by
  induction k generalizing h g ps σ l t c needs with
  | zero =>
    intro v e w
    obtain ⟨_,_,step,more,rep,safe,world⟩ := (joint n).1 m ds c v e w
    exact ⟨_,_,step,more,⟨rep,fun i eq lt => safe.2 (.inr em) i eq (before i lt)⟩,safe.1,world⟩
  | succ k ih =>
    by_cases lam : ∃ a b u e, t = .lam a b u e
    · obtain ⟨a,b,u,e,rfl⟩ := lam
      cases em with
      | lam body =>
        cases n with
        | zero => intro _ eq; contradiction
        | succ n =>
          rename_i code
          intro _ eq world
          cases eq
          let box := Box.fn ps code
          have grow : Grows h (h.push box) := .push .refl box m.bound
          refine ⟨some h.size,h.push box,rfl,grow,?_,?_,world.push ds⟩
          · refine ⟨⟨.fn (by simp [box]) trivial (m.keep grow), ?_, trivial⟩,?_⟩
            · intro _ i hit lt; cases hit; exact (Nat.lt_irrefl _ (before _ lt)).elim
            intro s x q next _ arg dq
            have read := next.read (i := h.size) (b := box) (by simp)
            refine HeapModel.Rel.frame (w := referenceModel A) ?_ growFrame
            refine Sim.loaded read fun _ => ih (fun i lt => Nat.lt_of_lt_of_le (before i lt) (grow.trans next).size) (.cons arg (m.keep (grow.trans next)))
              (ds.cons dq) body _
          · intro i hit; cases hit; exact world.fresh _ (Nat.le_refl _)
    · have unknown : under (k+1) t = .unknown := by
        cases t <;> first | rfl | exact (lam ⟨_,_,_,_,rfl⟩).elim
      rw [unknown]
      intro v e w
      obtain ⟨_,_,step,more,rep,safe,world⟩ := (joint n).1 m ds c v e w
      have app : Calls A (enter (evalAt n)) (applyFn (eval n)) :=
        calls fun m d c => ((joint n).1 m d c).weaken fun _ a => a.1
      exact ⟨_,_,step,more,HeapModel.Ready.any (w := referenceModel A) (fun f x d _ => HeapModel.Rel.frame (w := referenceModel A) (app f x d) growFrame) (k+1) needs rep,safe.1,world⟩


theorem armSupplied {d σ l arm c} {vs : List Value} {qs : List Ptr}
    {start : Nat → Prop} {again rec} (before : ∀ i, start i → i < h.size)
    (m : Many h g ps) (ds : AllowedAll A ps) (args : Many h vs qs)
    (edges : AllowedAll A qs) (em : Emits d σ l arm c)
    (rows : List (Root × Bool)) (n : Nat)
    (next : ∀ {s v p r}, Grows h s → Rep s v p → (v,r,true) ∈ vs.zip rows →
      Sim A (fun q => Allowed A q ∧ TracksOn start ps r q) s Rep (again v) (rec p)) :
    Sim A (fun p => Allowed A p ∧ TracksOn start ps
      (substitute id rows (under (Root.arity (rows.map Prod.snd)) arm)) p) h Rep
      (evalAt n g c >>= fun f => feed (enter (evalAt n)) again f (vs.zip (rows.map Prod.snd)))
      (eval n ps c >>= fun p => feed (applyFn (eval n)) rec p (qs.zip (rows.map Prod.snd))) := by
  refine (readyEval (n := n) before m ds em (Root.arity (rows.map Prod.snd)) (HeapModel.pending rows qs)).bind fun a f df => ?_
  exact HeapModel.feedReady (w := referenceModel A) rows
    (fun b r hit _ _ _ => HeapModel.Rel.frame (w := referenceModel A) (next (a.trans b) r hit) growFrame) (args.keep a) edges f df

private theorem armUniform {d σ l arm c} {vs : List Value} {qs : List Ptr}
    {start : Nat → Prop} {again rec} (before : ∀ i, start i → i < h.size)
    (m : Many h g ps) (ds : AllowedAll A ps) (args : Many h vs qs)
    (edges : AllowedAll A qs) (em : Emits d σ l arm c)
    (bits : List Bool) (grant : Bool) (n : Nat)
    (next : ∀ {s v p}, Grows h s → Rep s v p → (v,true) ∈ vs.zip bits →
      Sim A (fun q => Allowed A q ∧ TracksOn start ps (argRoot grant) q) s Rep (again v) (rec p)) :
    Sim A (fun p => Allowed A p ∧ TracksOn start ps (afterArgs (parameters grant bits) arm) p) h Rep
      (evalAt n g c >>= fun f => feed (enter (evalAt n)) again f (vs.zip bits))
      (eval n ps c >>= fun p => feed (applyFn (eval n)) rec p (qs.zip bits)) := by
  have len := Direct.parameters_length grant bits
  have sim := armSupplied (again := again) (rec := rec) before m ds args edges em
    (bits.map fun b => (argRoot grant,b)) n (by
      intro s v p r a x hit
      rw [List.zip_map_right] at hit
      obtain ⟨⟨w,b⟩,mem,eq⟩ := List.mem_map.mp hit
      cases eq
      exact next a x mem)
  simpa only [List.map_map,Function.comp_def,show (fun x : Bool => x) = id from rfl,List.map_id,uniform,← len,under,Direct.fold_under] using sim

theorem armSim {d σ l arm c} {vs : List Value} {qs : List Ptr}
    (m : Many h g ps) (ds : AllowedAll A ps) (args : Many h vs qs)
    (edges : AllowedAll A qs) (em : Emits d σ l arm c)
    (bits : List Bool) (rs : List (List Bool)) (bs : List Code) (n : Nat) :
    Sim A (fun p => Allowed A p ∧ Tracks h ps (Root.after (Root.arity bits) arm) p) h Rep
      (evalAt n g c >>= fun f => feed (enter (evalAt n)) (dispatchAt n g rs bs) f (vs.zip bits))
      (eval n ps c >>= fun p => feed (applyFn (eval n)) (dispatch n ps rs bs) p (qs.zip bits)) := by
  rw [← afterArgs_borrow]
  exact armUniform (start := (· < h.size)) (fun _ => id) m ds args edges em bits false n
    (fun a r _ => ((joint n).2 (m.keep a) ds rs bs r).weaken fun _ d => ⟨d,fun _ _ _ => trivial⟩)

/-- An earlier address can originate at the selected arm or at an
actual recursive field of that constructor. This witness lives in Prop. -/
inductive Via (ps : List Ptr) (rs : List (List Bool)) (bs : List Expr) : Value → Nat → Prop
  | here {k j xs bits arm z} (route : rs[j]? = some bits) (tag : bs[j]? = some arm)
      (source : match afterArgs (parameters true bits) arm with
        | .slot i => ps[i]?.getD none = some z
        | .fresh => False
        | .unknown => True) : Via ps rs bs (.node k j xs) z
  | child {k j xs bits x z} (route : rs[j]? = some bits) (field : (x,true) ∈ xs.zip bits)
      (sub : Via ps rs bs x z) : Via ps rs bs (.node k j xs) z

def Earlier (h : Store) (ps : List Ptr) (rs : List (List Bool)) (bs : List Expr) (v : Value) (p : Ptr) :=
  ∀ z, p = some z → z < h.size → Via ps rs bs v z

theorem Via.notFresh {rs bs z} (path : Via ps rs bs v z) (all : FreshArms rs bs) : False := by
  induction path with
  | here row tag src => rw [all _ _ _ row tag] at src; exact src
  | child _ _ _ ih => exact ih

theorem dispatchSources {d σ l} {bs : List Expr} {cs : List Code} {rs : List (List Bool)}
    (len : cs.length = bs.length)
    (arms : ∀ (i : Nat) b c, bs[i]? = some b → cs[i]? = some c → Emits d σ l b c)
    (n : Nat) (env : Many h g ps) (ds : AllowedAll A ps)
    (val : Rep h v p) :
    Sim A (fun q => Allowed A q ∧ Earlier h ps rs bs v q) h Rep
      (dispatchAt n g rs cs v) (dispatch n ps rs cs p) := by
  induction n generalizing h v p with
  | zero => intro _ e; rw [dispatchAt,dispatchWith.eq_def] at e; contradiction
  | succ n ih =>
    rw [dispatchAt,dispatchWith.eq_def,dispatch.eq_def]
    have idle : ∀ {w}, Sim A (fun q => Allowed A q ∧ Earlier h ps rs bs w q) h Rep
        (pure .absent) (pure none) :=
      fun {_} => Sim.ret RepFor.absent ⟨fun _ => nofun,fun _ => nofun⟩
    cases val with
    | absent => exact idle
    | fn e _ _ | pair e _ _ => exact Sim.loaded e fun _ => idle
    | @node i xs qs k j e m =>
      refine Sim.loaded e fun edges => ?_
      simp only [withArm,Eval.select]
      cases route : rs[j]? with
      | none => exact idle
      | some bits =>
        cases tag : cs[j]? with
        | none => exact idle
        | some c =>
          have lt := (List.getElem?_eq_some_iff.mp tag).choose
          have pick := List.getElem?_eq_getElem (l := bs) (i := j) (by omega)
          let src := Via ps rs bs (.node k j xs)
          refine (armUniform (start := fun z => z < h.size ∧ ¬src z)
            (again := dispatchAt n g rs cs) (rec := dispatch n ps rs cs)
            (fun _ lt => lt.1) env ds m edges (arms j _ _ pick tag) bits true n
            (fun a r member => (ih (env.keep a) r).weaken fun _ z =>
              ⟨z.1,fun i eq lt => lt.2 (.child route member
                (z.2 i eq (Nat.lt_of_lt_of_le lt.1 a.size)))⟩)).weaken ?_
          rintro q ⟨allow,tr⟩
          refine ⟨allow,?_⟩
          intro z hit lt
          by_cases yes : src z
          · exact yes
          exact .here route pick (tr z hit ⟨lt,yes⟩)

theorem freshDispatch {d σ l} {bs : List Expr} {cs : List Code} {rs : List (List Bool)}
    (len : cs.length = bs.length)
    (arms : ∀ (i : Nat) b c, bs[i]? = some b → cs[i]? = some c → Emits d σ l b c)
    (fresh : FreshArms rs bs) (n : Nat) (env : Many h g ps) (ds : AllowedAll A ps)
    (val : Rep h v p) :
    Sim A (fun q => Allowed A q ∧ Tracks h [] .fresh q) h Rep
      (dispatchAt n g rs cs v) (dispatch n ps rs cs p) :=
  (dispatchSources len arms n env ds val).weaken fun _ out =>
    ⟨out.1,fun i hit lt => (out.2 i hit lt).notFresh fresh⟩

#print axioms dispatchSources
#print axioms freshDispatch
#print axioms armSupplied
#print axioms armSim
end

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
theorem RepFor.cut {B : Type} {valid : B → Prop} {h v} {n : Nat}
    (r : RepFor valid h v p) (base : ClosedFor (h.shrink n))
    (ok : limit p ≤ n) : RepFor valid (h.shrink n) v p := by
  apply r.move (live := fun p => limit p ≤ (h.shrink n).size)
  · intro i b e inside
    have lt : i < (h.shrink n).size := inside
    have read : (h.shrink n)[i]? = some b := by
      rw [Array.getElem?_eq_getElem lt,Array.getElem_shrink lt]
      exact (Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp e).choose).symm.trans e
    exact ⟨read,base read⟩
  · rw [Array.size_shrink]; exact Nat.le_min.mpr ⟨ok,r.bound⟩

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

@[inline] def trim (h : Store) (p : Ptr) (s : Store) :=
  s.shrink (max h.size (limit p))

/-- A closed call retains exactly the prefix ending at its result.
Changing cell representation commutes with this operation. -/
@[inline] def trimResult {α : Type} (r : Ptr × Array α) :=
  (r.1,r.2.shrink (limit r.1))

theorem trimResult_map {α β : Type} (f : α → β) (r : Ptr × Array α) :
    trimResult (r.1,r.2.map f) = (r.1,(trimResult r).2.map f) := by
  simp only [trimResult,Prod.mk.injEq,true_and]
  apply Array.toList_inj.mp
  simp

def run (n : Nat) (ps : List Ptr) (c : Code) (h : Store) : E (Ptr × Store) := do
  let (p,s) ← (eval n ps c).run h
  return (p,trim h p s)

#print axioms RepFor.rename
#print axioms joint
#print axioms RepFor.cut
end AutoRegion.Joint
