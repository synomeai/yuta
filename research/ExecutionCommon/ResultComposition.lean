import UseSplit

/-! Result dependencies across a binder. `plug` acts on the existing summaries,
not source syntax. Its specification is ReadSub.pass on every alias route.
The execution-use component models substitution, not eager evaluation of
an unused argument. No exact heap liveness or new execution order is assumed.
Check with the same reference checkout as UseSplit, after building UseSplit. -/
namespace ResultComposition
open UK2 UK3 Yuta.Memory ReadSub
open ResultSub (supp)
open UK3.Usage (replaceTop)

-- A direct reference can become an interior reference, never the reverse.
def Valid (x : Need) : Prop :=
  ∀ i, (x.ask false i = true → x.ask true i = true) ∧
       (x.ask true i = true → x.use i = true)

theorem valid (t : Tree) : Valid (need t) := by
  intro i
  refine ⟨?_,ResultSub.reads t true i⟩
  cases t <;> simp [need,Fused.Algebra.eval,alg,fixed,make,openWith]

-- The last disjunct is essential when q opens its operand. An input
-- already inside x can survive even if the shell of x is discarded.
def plug (x q : Need) : Need where
  use i := (q.use 0 && x.use i) || q.use (i+1)
  ask b i := (q.ask b 0 && x.ask true i) || q.ask b (i+1) ||
             (q.use 0 && x.ask false i)

variable {x q : Need}

theorem Valid.plugged (hx : Valid x) (hq : Valid q) : Valid (plug x q) := by
  intro i
  specialize hx i
  have h := hq 0
  have k := hq (i+1)
  simp only [plug]
  grind

private theorem point (x : Need) (hq : Valid q) (b : Bool) (i : Nat) (c : Bool) :
    (if c then (plug x q).use i else (plug x q).ask b i) =
    ((q.ask b 0 && (if c then x.use i else x.ask true i)) ||
     (q.use 0 && (if c then x.use i else x.ask false i)) ||
     (if c then q.use (i+1) else q.ask b (i+1))) := by
  have h := hq 0
  cases c <;> cases b <;> simp only [plug] <;> grind

private theorem expand (x : Need) (hq : Valid q) (b : Bool) (xs : Route) :
    query b (plug x q) xs =
      ((q.ask b 0 && query true x xs) || (q.use 0 && query false x xs) ||
       query b q (xs.map fun (i,c) => (i+1,c))) := by
  induction xs with
  | nil => simp [query]
  | cons a xs ih =>
    obtain ⟨i,c⟩ := a
    simp only [query,List.any_cons,List.map_cons,point x hq] at ih ⊢
    rw [ih]
    grind

theorem query_plug (hx : Valid x) (hq : Valid q) (b : Bool) (xs : Route) :
    query b (plug x q) xs = query b q (pass x xs) := by
  have mono : query false x xs = true → query true x xs = true := by
    simp only [query,List.any_eq_true]
    rintro ⟨⟨i,c⟩,mem,h⟩
    refine ⟨⟨i,c⟩,mem,?_⟩
    cases c
    · exact (hx i).1 h
    · exact h
  have h := hq 0
  rw [expand x hq]
  unfold pass keeps
  split
  · simp only [query,List.any_cons] at *
    cases b <;> grind
  · grind

-- Lift a producer past one untouched binder and exchange the nearest two.
private def reindex (ρ : Nat → Option Nat) (n : Need) : Need :=
  ⟨fun i => (ρ i).any n.use, fun b i => (ρ i).any (n.ask b)⟩

def liftOne := reindex (fun i => match i with | 0 => none | j+1 => some j)
def exchange := reindex (fun i => some (match i with
  | 0 => 1 | 1 => 0 | j+2 => j+2))

-- Contexts, newest first: x : Γ, y : X :: Γ, body : Y :: X :: Γ.
-- Either discharge y first or propagate x to both y and the body first.
theorem compose (x y body : Need) (hb : Valid body) :
    plug x (plug y body) =
      plug (plug x y) (plug (liftOne x) (exchange body)) := by
  unfold plug
  congr 1
  · funext i
    simp [liftOne,exchange,reindex]
    grind
  · funext b i
    simp [liftOne,exchange,reindex]
    have h := hb 0
    cases b <;> grind

theorem chain (hx : Valid x) {y : Need} (hy : Valid y) (hq : Valid q)
    (b : Bool) (xs : Route) :
    query b (plug x (plug y q)) xs = query b q (pass y (pass x xs)) := by
  rw [query_plug hx (hy.plugged hq),query_plug hy hq]

-- Independent arguments may be grouped before or after substitution.
-- This is a law of dependency summaries, not a parallel execution theorem.
theorem distribute (x p q : Need) :
    plug x (ReadSub.join p q) = ReadSub.join (plug x p) (plug x q) := by
  unfold plug ReadSub.join fixed
  congr 1
  · funext i; simp only [both]; grind
  · funext b i; simp only [both]; grind

theorem reuse (x q : Need) :
    plug x (ReadSub.join q q) = ReadSub.make (plug x q) := by
  rw [distribute]
  have idem (m : ReadSub.Mask) : both m m = m := funext fun i => Bool.or_self _
  unfold ReadSub.join ReadSub.make
  rw [idem,idem]

-- Decompose the result equation into the kernel's ordinary top substitution
-- and one weighted interior contribution. Representatives may have arbitrary
-- grades, including many. No new usage operation is required.
theorem graded (x q : Need) (b : Bool) (whole inner demand reads : Uses)
    (hw : supp whole = x.ask true) (hi : supp inner = x.ask false)
    (hd : supp demand = q.ask b) (hr : supp reads = q.use) :
    (plug x q).ask b =
      supp (plus (replaceTop whole demand) (times (reads 0) inner)) := by
  rw [ResultSub.add,ResultSub.subst,hw,hd]
  have weighted : supp (times (reads 0) inner) =
      fun i => supp reads 0 && supp inner i := by
    funext i
    change ResultSub.present ((reads 0).get 1 * (inner i).get 1) =
      (ResultSub.present ((reads 0).get 1) && ResultSub.present ((inner i).get 1))
    cases (reads 0).get 1 <;> cases (inner i).get 1 <;> rfl
  rw [weighted,hr,hi]
  rfl

-- Graded substitution bounds every composed result, including reuse.
-- The actual grade can be many even on a path not taken at run time.
theorem paid {d g g' a t p z w u} (arg : Paid d g a p w) (body : Paid d g' t z u)
    (b : Bool) :
    UseSplit.Part (replaceTop w u) ((plug (need p) (need z)).ask b) := by
  have reads {d g a p w} (h : Paid d g a p w) (i : Nat) :
      (need p).use i = true → supp w i = true := by
    rw [ReadSub.usage]
    intro yes
    unfold supp
    cases e : (w i).get 1 with
    | none => exact Bool.noConfusion (yes.symm.trans ((h.tracks i).1 e))
    | once | many => rfl
  apply UseSplit.ofSubset
  intro i hit
  rw [ResultSub.subst]
  have h := (valid p).plugged (valid z) i
  have k := reads arg i
  have l := reads body 0
  have m := reads body (i+1)
  simp only [plug] at hit h
  cases b <;> grind

-- One head substitution, with the same input and body at all three levels.
theorem beta {d g a t p z w u binder} (arg : Paid d g a p w)
    (body : Paid d (binder::g) t z u) (σ : UK3.Sub) (b : Bool) (xs : Route) :
    let n := plug (need p) (need z)
    UK2.subst [UK3.run σ a] (UK3.run (UK3.up σ) t) =
      UK3.run (UK3.Compute.push σ (UK3.run σ a)) t ∧
    UseSplit.Part (replaceTop w u) (n.ask b) ∧
    query b n xs = query b (need z) (pass (need p) xs) :=
  ⟨UK3.Compute.beta _ _ _, paid arg body b, query_plug (valid p) (valid z) b xs⟩

open Arena
-- Safe for an old address across two actual evaluations. The caller still
-- has to protect its own roots; this theorem only concerns the returned value.
theorem resultSafe {sh t a z xs i h w r o v m body final out y rest}
    (ev : Eval sh h (selectEnv (Tree.reads t) r) t w o v)
    (frame : ReadSub.Frame r rest)
    (ev' : Eval sh w (selectEnv (Tree.reads body) (some ⟨m,v⟩::rest)) body final out y)
    (p : a <+: z) (ord : Ordered a) (fit : Fits ⟨z,i⟩ w)
    (post : Fits ⟨z,i⟩ final) (lt : i < h.length)
    (low : Below (r.filterMap id) a.length)
    (cov : Covers a r i xs)
    (bound : Below (Lifetime.inputs body.reads (some ⟨m,v⟩::r)) z.length)
    (b : Bool) (free : query b (plug (need t) (need body)) xs = false) :
    safe ⟨z,i⟩ b y := by
  rw [query_plug (valid t) (valid body)] at free
  have next := passSound ev p ord fit lt low cov m
  have sub : ReadSub.Frame (selectEnv body.reads (some ⟨m,v⟩::r))
      (selectEnv body.reads (some ⟨m,v⟩::rest)) := by
    intro j s get addr eq
    obtain ⟨used,old⟩ := selected get
    have take (u : Slot) (h : (some (Slot.mk m v)::r)[j]? = some (some u)) :
        (selectEnv body.reads (some ⟨m,v⟩::r))[j]? = some (some u) := by
      have e := select_at body.reads (some ⟨m,v⟩::r) j
      rw [used,h] at e
      cases h' : (selectEnv body.reads (some ⟨m,v⟩::r))[j]? <;> simp [h'] at e ⊢
      exact e
    cases j with
    | zero => exact ⟨s,take s old,eq⟩
    | succ j =>
      obtain ⟨u,hit,ptr⟩ := frame j s old addr eq
      exact ⟨u,take u hit,ptr⟩
  exact (semantics ev').2.2 _ post (Nat.lt_of_lt_of_le lt (semantics ev).1.length_le)
    b (sub.env (pull (List.prefix_refl _) fit.1 bound next free))

-- Executable on two already generated fragments. No evaluation of Tree,
-- inspection of instructions, or choice of lane depth is needed.
def returning (a t : UnifiedRelease.Output) : Need := plug a.rights t.rights

theorem emitted {sig g a t p z w u binder}
    (x : UnifiedRelease.Source sig g a)
    (q : UnifiedRelease.Source sig (binder::g) t)
    (arg : Paid (Param.flat sig) g a p w)
    (body : Paid (Param.flat sig) (binder::g) t z u) (b : Bool) (xs : Route) :
    let n := returning (UnifiedRelease.emit x) (UnifiedRelease.emit q)
    UseSplit.Part (replaceTop w u) (n.ask b) ∧
    query b n xs = query b (need z) (pass (need p) xs) := by
  simp only [returning, (UnifiedRelease.outputs x arg).1, (UnifiedRelease.outputs q body).1]
  exact ⟨paid arg body b,query_plug (valid p) (valid z) b xs⟩

-- Returning the argument unchanged preserves both observations.
theorem returnVar (hx : Valid x) : plug x (need (.var 0)) = x := by
  cases x with
  | mk u a =>
    unfold plug
    congr 1
    · funext i; change (true && u i || ((i+1) == 0)) = u i; simp
    · funext b i
      have h := hx i
      change (a false i = true → a true i = true) ∧ _ at h
      change (b && (0 == (0 : Nat)) && a true i || b && ((i+1) == 0) ||
        true && a false i) = a b i
      cases b <;> simp <;> grind

-- Same use and full result mask. Passing the input directly and wrapping
-- it in a pair differ when the consumer opens the returned shell.
theorem fullOnlyFails :
    let direct := need (.var 0)
    let wrapped := need (.pair linear .index (.cons (.var 0) .nil))
    let consumer := need (.split linear .index (.var 0) (.var 1))
    direct.use = wrapped.use ∧ direct.ask true = wrapped.ask true ∧
    (plug direct consumer).ask true 0 = false ∧
    (plug wrapped consumer).ask true 0 = true := by
  refine ⟨?_,?_,rfl,rfl⟩ <;> funext i <;>
    simp [need,Fused.Algebra.eval,Fused.Algebra.args,alg,make,join,fixed,both,ReadSub.zero]

#print axioms distribute
#print axioms reuse
#print axioms graded
#print axioms query_plug
#print axioms compose
#print axioms chain
#print axioms beta
#print axioms emitted
#print axioms resultSafe
#print axioms returnVar
#print axioms fullOnlyFails
end ResultComposition
