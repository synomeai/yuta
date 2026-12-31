import Yuta.Kernel.Environment

namespace Yuta.Term.Incremental

-- Globals are stored newest first. A checkpoint covers the oldest declarations.
def start (d : Env) : E Env := do
  let mut p : Env := {}
  unless d.data.eraseDups == d.data do throw "duplicate data claim"
  for (id,transparent,f) in d.families.reverse do
    p ← if transparent then declareData p id f else declare p id f
  unless p.data == d.data do throw "invalid data registry"
  return p

def step (closed : Bool) (e : Entry) (p : Env) : E (ForInStep Env) := do
  if closed && !(e.source matches .definition _) then throw "unresolved input"
  return .yield (← p.extend e)

def run (closed : Bool) (p : Env) (xs : List Entry) : E Env :=
  forIn xs p (step closed)

def replay (d : Env) (closed : Bool) : E Env := do
  run closed (← start d) d.globals.reverse

theorem rebuild_eq (d : Env) (closed : Bool) :
    d.rebuild closed = (do let _ ← replay d closed; pure ()) := by
  unfold Env.rebuild replay start run step
  simp only [bind_assoc]
  split <;> simp only [bind_assoc]
  all_goals first | rfl | (apply congrArg; funext p; split <;> simp only [bind_assoc, pure_bind] <;> rfl)

theorem run_cons (c : Bool) (p : Env) (e : Entry) (xs : List Entry) :
    run c p (e :: xs) =
      if c && !(e.source matches .definition _) then .error "unresolved input"
      else p.extend e >>= fun q => run c q xs := by
  unfold run
  rw [List.forIn_cons]
  unfold step
  cases h : e.source <;> cases c <;> cases p.extend e <;> rfl

theorem run_append (c : Bool) (p : Env) (xs ys : List Entry) :
    run c p (xs ++ ys) = (run c p xs >>= fun q => run c q ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append, run_cons, run_cons]
    cases e.source <;> cases c <;> simp [ih, bind_assoc] <;> rfl

def append (d : Env) (more : List Entry) : Env :=
  {d with globals := more.reverse ++ d.globals}

-- The equation is erased. Only the reconstructed state is needed at runtime.
structure Checkpoint (d : Env) (closed : Bool) where
  state : Env
  valid : replay d closed = .ok state

variable {d : Env} {closed : Bool}

theorem resume_eq (cp : Checkpoint d closed) (more : List Entry) :
    replay (append d more) closed = run closed cp.state more := by
  change (start d >>= fun p => run closed p (more.reverse ++ d.globals).reverse) = _
  rw [List.reverse_append, List.reverse_reverse]
  simp only [run_append, ← bind_assoc]
  change (replay d closed >>= _) = _
  rw [cp.valid]
  rfl

def save (d : Env) (closed : Bool) : E (Checkpoint d closed) :=
  match h : replay d closed with
  | .error msg => .error msg
  | .ok p => .ok ⟨p,h⟩

-- A successful audit certifies both reconstruction and declaration scope.
structure Verified (d : Env) (closed : Bool) extends Checkpoint d closed where
  scopeOK : d.scoped = true

def verify (d : Env) (closed : Bool) : E (Verified d closed) := do
  let cp ← save d closed
  if h : d.scoped then return ⟨cp,h⟩
  throw "unbound declaration variable"

def outcome {α : Type} : E α → E Unit
  | .error msg => .error msg
  | .ok _ => .ok ()

theorem verify_eq (d : Env) (closed : Bool) :
    outcome (verify d closed) = d.audit closed := by
  unfold verify save Env.audit
  rw [rebuild_eq]
  split <;> rename_i h <;> (conv => rhs; rw [h])
  · rfl
  · by_cases s : d.scoped = true <;> simp only [s, ↓reduceDIte, ↓reduceIte, Bind.bind, Except.bind] <;> rfl

def scopedMore (more : List Entry) : Bool :=
  more.all (fun e => fixedAt 0 e.binding.ty)

theorem scoped_eq (ok : d.scoped = true) (more : List Entry) :
    (append d more).scoped = scopedMore more := by
  unfold Env.scoped at ok
  simp only [append, Env.scoped, List.all_append, List.all_reverse,
    Bool.and_assoc, ok, Bool.and_true, scopedMore]

def advance (v : Verified d closed) (more : List Entry) :
    E (Verified (append d more) closed) :=
  match h : run closed v.state more with
  | .error msg => .error msg
  | .ok p =>
    if s : scopedMore more then
      .ok ⟨⟨p,(resume_eq v.toCheckpoint more).trans h⟩,(scoped_eq v.scopeOK more).trans s⟩
    else .error "unbound declaration variable"

theorem advance_eq (v : Verified d closed) (more : List Entry) :
    outcome (advance v more) = (append d more).audit closed := by
  unfold advance Env.audit
  rw [rebuild_eq, resume_eq v.toCheckpoint, scoped_eq v.scopeOK]
  split <;> rename_i h <;> (conv => rhs; rw [h])
  · rfl
  · by_cases s : scopedMore more = true <;> simp only [s, ↓reduceDIte, ↓reduceIte, Bind.bind, Except.bind] <;> rfl

-- An existing successful audit guarantees that a checkpoint can be obtained.
-- Retain the value returned by verify to avoid replaying that audit.
theorem verified_iff (d : Env) (closed : Bool) :
    d.audit closed = .ok () ↔ ∃ v, verify d closed = .ok v := by
  rw [← verify_eq]
  cases verify d closed <;> simp [outcome]

theorem advance_iff (v : Verified d closed) (more : List Entry) :
    (append d more).audit closed = .ok () ↔ ∃ w, advance v more = .ok w := by
  rw [← advance_eq v]
  cases advance v more <;> simp [outcome]

end Yuta.Term.Incremental
