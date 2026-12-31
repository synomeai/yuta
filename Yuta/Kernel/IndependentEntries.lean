import Yuta.Kernel.Incremental

namespace Yuta.Term.Incremental

-- The checker consults the first matching global and charges its slot.
def lookup (d : Env) (k : String) :=
  (d.globals.zipIdx.find? (fun (e,_) => e.name == k)).map
    fun (e,i) => (e.binding.ty,i)

def refs : Expr → List String
  | .global k => [k]
  | .var _ | .univ _ => []
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => refs a ++ refs b
  | .pack a b c | .split a b c => refs a ++ refs b ++ refs c
  | .fam _ xs | .intro _ _ xs => (xs.map refs).flatten
  | .elim _ _ m bs x => refs m ++ (bs.map refs).flatten ++ refs x

def modes (d : Env) := d.globals.map fun e => e.binding.mode

structure Frame (d e : Env) : Prop where
  families : d.families = e.families
  data : d.data = e.data
  usage : modes d = modes e

def Agrees (d e : Env) (keys : List String) :=
  ∀ k ∈ keys, lookup d k = lookup e k

variable {d e : Env}

private theorem both {xs ys} : Agrees d e (xs ++ ys) ↔ Agrees d e xs ∧ Agrees d e ys := by
  simp [Agrees, or_imp, forall_and]

private theorem each {xs : List Expr} :
    Agrees d e (xs.map refs).flatten ↔ ∀ x ∈ xs, Agrees d e (refs x) := by
  induction xs <;> simp_all [both]
  simp [Agrees]

private theorem args_eq {f g : Bool → Expr → E Info} (a : Bool) (bs : Ctx) (xs : List Expr)
    (h : ∀ x ∈ xs, ∀ b, f b x = g b x) : checkArgs f a bs xs = checkArgs g a bs xs := by
  unfold checkArgs
  generalize ([] : List Expr) = seen
  induction xs generalizing bs seen with
  | nil => cases bs <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.forall_mem_cons] at h
      rw [checkArgsFrom, checkArgsFrom, h.1, ih _ h.2 _]

private theorem map_eq {α β : Type} {f g : α → E β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.mapM_cons, List.mapM_cons, h.1, ih h.2]

private theorem loop_eq {α : Type} (mode : α → YutaUsage.Grant) {xs ys : List α}
    (h : xs.map mode = ys.map mode)
    (f : YutaUsage.Grant → Nat → PUnit → E (ForInStep PUnit)) :
    forIn xs.zipIdx PUnit.unit (fun x s => f (mode x.1) x.2 s) =
    forIn ys.zipIdx PUnit.unit (fun x s => f (mode x.1) x.2 s) := by
  have eq := congrArg (fun l : List YutaUsage.Grant =>
    forIn l.zipIdx PUnit.unit (fun x s => f x.1 x.2 s)) h
  simpa only [List.zipIdx_map, List.forIn_map, Prod.map, id] using eq

theorem inference (frame : Frame d e) (n : Nat) (t : Expr) (h : Agrees d e (refs t))
    (a : Bool) (g : Ctx) : infer d n a g t = infer e n a g t := by
  induction n generalizing a g t with
  | zero => rfl
  | succ n ih =>
    cases t <;> rw [infer.eq_def, infer.eq_def] <;>
      simp only [refs, both, each] at h <;>
      simp only [family, frame.families, frame.data]
    case global k =>
      have eq := h k (by simp)
      unfold lookup at eq
      cases l : d.globals.zipIdx.find? (fun (a,_) => a.name == k) <;>
        cases r : e.globals.zipIdx.find? (fun (a,_) => a.name == k) <;>
        simp only [l,r,Option.map_none,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq ⊢
      all_goals first | contradiction | rfl | rw [eq.1,eq.2]
    case pi | sigma => simp only [ih _ h.1, ih _ h.2]
    case split => simp only [ih _ h.1.1, ih _ h.1.2, ih _ h.2]
    case app => simp only [ih _ h.1, checkArgs, checkArgsFrom, ih _ h.2]
    case pack => simp only [ih _ h.1.1, checkArgs, checkArgsFrom, ih _ h.1.2, ih _ h.2]
    case fam | intro =>
      have q := fun live bs => args_eq (f := fun b => infer d n b g)
        (g := fun b => infer e n b g) live bs _ (fun x hx b => ih x (h x hx) b g)
      simp only [q]
    case lam =>
      have modesEq : (g ++ d.globals.map Entry.binding).map Binder.mode =
          (g ++ e.globals.map Entry.binding).map Binder.mode := by
        simp only [List.map_append, List.map_map]
        exact congrArg (g.map Binder.mode ++ ·) frame.usage
      have loop := fun (p : Info) => loop_eq Binder.mode modesEq (fun mode i _ => do
        if mode.weight.get 0 == .many || (p.use (i+1)).get 0 == 0 then
          pure (.yield PUnit.unit)
        else throw "capture" >>= fun (_ : Unit) => pure (.yield PUnit.unit))
      simp only [ih _ h.1, ih _ h.2, loop]
    case elim id routes m bs x =>
      let plan := fun (env : Env) (z : (Row × Nat) × List Bool × Expr) => do
        let scope ← branchScope id z.1.1 z.2.1 m
        let q ← infer env n a g z.2.2
        same q.ty (scope.expected id z.1.2 z.1.1 m)
        pure (scope.recursive,q)
      have plans (rows : List Row) :
          (rows.zipIdx.zip (routes.zip bs)).mapM (plan d) =
          (rows.zipIdx.zip (routes.zip bs)).mapM (plan e) := by
        apply map_eq
        rintro ⟨r,b,t⟩ mem
        have ht := (List.of_mem_zip (List.of_mem_zip mem).2).2
        simp only [plan, ih t (h.1.2 t ht)]
      unfold plan at plans
      simp only [ih _ h.1.1, ih _ h.2, plans]

def dependencies (x : Entry) :=
  refs x.binding.ty ++ match x.source with
    | .definition body => refs body
    | _ => []

structure Independent (d e : Env) (x : Entry) : Prop extends Frame d e where
  duplicate : d.globals.any (·.name == x.name) = e.globals.any (·.name == x.name)
  reads : Agrees d e (dependencies x)

-- Factor the checks from the environment returned on success.
private def inspect (d : Env) (e : Entry) : E Unit := do
  if d.globals.any (·.name == e.name) then throw "duplicate global"
  discard <| sortLevel (← infer d limit false [] e.binding.ty).ty
  e.binding.validate d.data
  if let .definition body := e.source then
    let p ← infer d limit true [] body
    same p.ty e.binding.ty
    for (dep,i) in d.globals.zipIdx do
      let u := p.use i
      if u.get 0 != 0 then
        unless dep.binding.mode.weight.get 0 == .many do throw "global capture"
        dep.binding.close true u

def push (d : Env) (x : Entry) := {d with globals := x :: d.globals}

private theorem extend_eq (d : Env) (x : Entry) :
    d.extend x = (do let _ ← inspect d x; pure (push d x)) := by
  rcases x with ⟨k,b,s⟩
  cases s <;> simp only [Env.extend, inspect, push]
  all_goals split <;> simp only [bind_assoc, pure_bind] <;> rfl

private theorem inspect_eq {x : Entry} (h : Independent d e x) :
    inspect d x = inspect e x := by
  have loop := fun (p : Info) => loop_eq (fun x : Entry => x.binding.mode) h.usage
    (fun mode i _ => do
      let u := p.use i
      if u.get 0 != 0 then
        unless mode.weight.get 0 == .many do throw "global capture"
        (Binder.mk mode (.univ 0)).close true u
      return .yield PUnit.unit)
  simp only [Binder.close] at loop
  have reads := both.mp h.reads
  have ty := inference h.toFrame limit _ reads.1
  unfold inspect
  rw [h.duplicate]
  cases hs : x.source with
  | definition body =>
    have dep := reads.2
    rw [hs] at dep
    simp only [ty, h.data, inference h.toFrame limit body dep, Binder.close, loop]
  | _ => simp only [ty, h.data]

-- Family identity is supplied by the shared family checkpoint. Everything
-- else can be tested with structural equality, including negative lookups.
def compatible (d e : Env) (x : Entry) : Bool :=
  d.data == e.data && modes d == modes e &&
  (d.globals.any (·.name == x.name) == e.globals.any (·.name == x.name)) &&
  (dependencies x).all (fun k => lookup d k == lookup e k)

theorem compatible_iff {x : Entry} (families : d.families = e.families) :
    compatible d e x = true ↔ Independent d e x := by
  simp only [compatible, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨fun h => ⟨⟨families,h.1.1.1,h.1.1.2⟩,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.data,h.usage⟩,h.duplicate⟩,h.reads⟩⟩

variable {x : Entry} {closed : Bool}

theorem transfer (h : Independent d e x) {p : Env}
    (old : run closed d [x] = .ok p) : run closed e [x] = .ok (push e x) := by
  rw [run_cons, extend_eq, inspect_eq h] at old
  rw [run_cons, extend_eq]
  cases hs : x.source <;> cases closed <;> cases eq : inspect e x <;>
    rw [hs, eq] at old <;> first | rfl | contradiction

-- The old prefix and its successful extension are retained separately.
-- The new prefix must already be verified. No old body is copied into it.
def reuse (old : Verified d closed) (after : Verified (append d [x]) closed)
    (fresh : Verified e closed) (h : Independent old.state fresh.state x) :
    Verified (append e [x]) closed := by
  have prev := after.valid
  rw [resume_eq old.toCheckpoint] at prev
  have scope := after.scopeOK
  rw [scoped_eq old.scopeOK] at scope
  exact ⟨⟨push fresh.state x, (resume_eq fresh.toCheckpoint [x]).trans (transfer h prev)⟩,
    (scoped_eq fresh.scopeOK [x]).trans scope⟩

theorem reuse_sound (old : Verified d closed) (after : Verified (append d [x]) closed)
    (fresh : Verified e closed) (h : Independent old.state fresh.state x) :
    (append e [x]).audit closed = .ok () := by
  have v := reuse old after fresh h
  unfold Env.audit
  rw [rebuild_eq, v.valid, v.scopeOK]
  rfl

-- A miss rechecks this declaration only. The resulting checkpoint can be
-- used for the next declaration regardless of whether this one was a hit.
def refresh (old : Verified d closed) (after : Verified (append d [x]) closed)
    (fresh : Verified e closed) (families : old.state.families = fresh.state.families) :
    E (Verified (append e [x]) closed) :=
  if h : compatible old.state fresh.state x then
    .ok (reuse old after fresh ((compatible_iff families).mp h))
  else advance fresh [x]

theorem refresh_eq (old : Verified d closed) (after : Verified (append d [x]) closed)
    (fresh : Verified e closed) (families : old.state.families = fresh.state.families) :
    refresh old after fresh families = advance fresh [x] := by
  unfold refresh
  split
  · rename_i hit
    obtain ⟨v,ok⟩ := (advance_iff fresh [x]).mp
      (reuse_sound old after fresh ((compatible_iff families).mp hit))
    rw [ok]
    suffices ∀ u v : Verified (append e [x]) closed, u = v by exact congrArg Except.ok (this _ v)
    rintro ⟨⟨p,hp⟩,_⟩ ⟨⟨q,hq⟩,_⟩
    cases Except.ok.inj (hp.symm.trans hq)
    rfl
  · rfl

theorem refresh_audit (old : Verified d closed) (after : Verified (append d [x]) closed)
    (fresh : Verified e closed) (families : old.state.families = fresh.state.families) :
    outcome (refresh old after fresh families) = (append e [x]).audit closed := by
  rw [refresh_eq, advance_eq]

end Yuta.Term.Incremental
