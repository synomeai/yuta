import YutaCheck.Check

/-! B3.2k. Finite search, no metavariables in YutaCore.
A failure is local to a branch. Keeping all leaves makes this an oracle,
not a proposed implementation for large searches. -/
namespace HoleSearch
open YutaCore YutaUsage YutaCheck

structure Search (ε α : Type) where
  leaves : List (Except ε α)

def next (f : α → Search ε β) : Except ε α → List (Except ε β)
  | .error e => [.error e]
  | .ok a => (f a).leaves

instance : Monad (Search ε) where
  pure x := ⟨[.ok x]⟩
  bind xs f := ⟨xs.leaves.flatMap (next f)⟩

def attempt (r : Except ε α) : Search ε α := ⟨[r]⟩
def choose (xs : List α) : Search ε α := ⟨xs.map Except.ok⟩
def answers (s : Search ε α) := s.leaves.filterMap Except.toOption

-- Equal choices in two holes are independent uses. A failed alternative
-- cannot modify the input to a sibling.
theorem branches (xs ys : List α) (k : α → Search ε β) :
    (choose (xs ++ ys) >>= k).leaves =
    (choose xs >>= k).leaves ++ (choose ys >>= k).leaves := by
  change ((xs ++ ys).map Except.ok).flatMap (next k) = _
  rw [List.map_append,List.flatMap_append]; rfl

theorem bindAssoc (s : Search ε α) (f : α → Search ε β) (k : β → Search ε γ) :
    ((s >>= f) >>= k).leaves = (s >>= fun a => f a >>= k).leaves := by
  change (s.leaves.flatMap (next f)).flatMap (next k) =
    s.leaves.flatMap (next fun a => f a >>= k)
  rw [List.flatMap_assoc]
  apply congrArg (fun h => s.leaves.flatMap h)
  funext x
  cases x <;> rfl

-- A cache entry has a fixed context. It has no permission to spend a slot.
structure Entry (g : Ctx n) where
  term : Term n
  ty : Term n
  typed : Typed g term ty
  valid : Valid term

-- A binder extension must transport the type and the term together.
-- Do not transport an allocation or reuse a closure permission.
def Entry.move {g : Ctx n} {h : Ctx m} {r : Ren n m} (e : Entry g)
    (w : Preserves g h r) : Entry h :=
  ⟨ren r e.term,ren r e.ty,e.typed.rename w,validRen e.valid r⟩

def indexTerm (fuel : Nat) (g : Ctx n) (t : Term n) : Result (Entry g) := do
  let ⟨ty,h⟩ ← infer fuel g t
  let v ← validate fuel t
  return ⟨t,ty,h,v.down⟩

def table (fuel : Nat) (g : Ctx n) (ts : List (Term n)) : Search Issue (Entry g) :=
  ⟨ts.map (indexTerm fuel g)⟩

structure Fill (g : Ctx n) (b : Mode) (a : Term n) where
  term : Term n
  plan : Plan n
  typed : AtType g term a
  uses : Uses g b.consumes term plan

def fill {g : Ctx n} (fuel : Nat) (b : Mode) (a : Term n) (e : Entry g) :
    Result (Fill g b a) := do
  let eq ← convert fuel e.ty a
  let h : AtType g e.term a := ⟨_,e.typed,eq.down⟩
  let ⟨p,u⟩ ← usage b
  return ⟨e.term,p,h,u⟩
where
  usage : (m : Mode) → Result (Usage g e.term m.consumes)
    | .index => .ok ⟨.missing,.skip⟩
    | .pass _ => scan fuel g e.term

-- No answers is a statement about this finite catalog only. It is
-- inconclusive even there if a conversion ran out of fuel.
inductive Status where
  | found | pending | exhausted
  deriving DecidableEq

def status (s : Search Issue α) : Status :=
  if !(answers s).isEmpty then .found
  else if s.leaves.any (fun | .error .unknown => true | _ => false) then .pending
  else .exhausted

structure Solved (g : Ctx n) (a : Term n) where
  term : Term n
  plan : Plan n
  checked : Accepted g term a plan

def finish (fuel : Nat) (g : Ctx n) (a t : Term n) : Result (Solved g a) := do
  let ⟨p,h⟩ ← certify fuel g t a
  return ⟨t,p,h⟩

-- Both holes may use the same table. The second type is recomputed for
-- the particular first answer. The whole pair must pass the original checker.
def pairBy {g : Ctx n} (fuel : Nat) (b c : Mode) (a : Term n) (body : Term (n+1))
    (left : Search Issue (Entry g)) (right : Entry g → Search Issue (Entry g)) :
    Search Issue (Solved g (.sigma b c a body)) := do
  let selected ← left
  let x ← attempt (fill fuel b a selected)
  let y ← attempt (fill fuel c (inst body x.term) (← right selected))
  let sig := Term.sigma b c a body
  if Budget g (Plan.pack b c x.plan y.plan).demand then
    attempt (finish fuel g sig (.pack sig x.term y.term))
  else attempt (.error (.rejected .budget))

def pairs {g : Ctx n} (fuel : Nat) (b c : Mode) (a : Term n) (body : Term (n+1))
    (left right : Search Issue (Entry g)) :=
  pairBy fuel b c a body left (fun _ => right)

-- Local plans give exactly the final resource footprint, even when the
-- second hole depends on the first and the result is checked by conversion.
theorem replay {g : Ctx n} {b c : Mode} {a : Term n} {body : Term (n+1)}
    (x : Fill g b a) (y : Fill g c (inst body x.term)) {p : Plan n} {r : Term n}
    (ok : Accepted g (.pack (.sigma b c a body) x.term y.term) r p) :
    Plan.pack b c x.plan y.plan = p := by
  have u : Uses g true (.pack (.sigma b c a body) x.term y.term)
      (.pack b c x.plan y.plan) := .pack .refl x.uses y.uses
  exact u.agree (Maps.identity _) ok.usage

-- A downstream obligation may mention both choices. Its type and its
-- inhabitant must receive the same substitution.
theorem discharge {g : Ctx n} {b c : Mode} {a : Term n} {body : Term (n+1)}
    (x : Fill g b a) (y : Fill g c (inst body x.term)) {t r : Term (n+2)}
    (h : AtType (.bind (.bind g b a) c body) t r) :
    AtType g (unpack t x.term y.term) (unpack r x.term y.term) :=
  h.substitute (pairMap x.typed y.typed)

-- Conditional on type formation, validity and local uses, the final budget
-- is necessary AND sufficient. No local lower-bound test is needed.
theorem budgetIff {g : Ctx n} {b c : Mode} {a : Term n} {body : Term (n+1)}
    (x : Fill g b a) (y : Fill g c (inst body x.term)) {r : Term n}
    (h : HasType g (.pack (.sigma b c a body) x.term y.term) r)
    (w : ValidCtx g) (v : Valid (.pack (.sigma b c a body) x.term y.term))
    (e : Valid r) :
    (∃ p, Accepted g (.pack (.sigma b c a body) x.term y.term) r p) ↔
      Budget g (Plan.pack b c x.plan y.plan).demand := by
  constructor
  · rintro ⟨p,ok⟩
    rw [replay x y ok]
    exact ok.budget
  · intro budget
    exact ⟨_, h,w,v,e,.pack .refl x.uses y.uses,budget⟩

theorem noLeak {g : Ctx n} {a : Term n} (s : Solved g a) (i : Fin n)
    (h : (modes g i).live = false) : s.plan.reads i = false :=
  s.checked.silent i h

theorem conserved {g : Ctx n} {a : Term n} (s : Solved g a) (i : Fin n)
    (h : (modes g i).low = (modes g i).weight) :
    s.plan.demand i = (modes g i).weight := s.checked.exact i h

end HoleSearch
