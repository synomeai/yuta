import research.UK2.Request
namespace UK2
open Expr

-- Only closed definitions already expanded against their declaration prefix
-- are substituted. Local indices are therefore unchanged under binders.
def expand (defs : List (String × Expr)) : Expr → Expr
  | .global s => (defs.lookup s).getD (.global s)
  | .pi k b a t => .pi k b (expand defs a) (expand defs t)
  | .lam k b a t => .lam k b (expand defs a) (expand defs t)
  | .app f x => .app (expand defs f) (expand defs x)
  | .sigma b c a t => .sigma b c (expand defs a) (expand defs t)
  | .pack s x y => .pack (expand defs s) (expand defs x) (expand defs y)
  | .split x m t => .split (expand defs x) (expand defs m) (expand defs t)
  | .fam id xs => .fam id (xs.map (expand defs))
  | .intro id j xs => .intro id j (xs.map (expand defs))
  | .elim id bits m bs x =>
    .elim id bits (expand defs m) (bs.map (expand defs)) (expand defs x)
  | t => t

def normal : Expr → Bool
  | .global _ => false
  | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => normal a && normal b
  | .app f x => (step (.app f x)).isNone && normal f && normal x
  | .pack a x y => normal a && normal x && normal y
  | .split x m t => (step (.split x m t)).isNone && normal x && normal m && normal t
  | .intro _ _ xs | .fam _ xs => (xs.map normal).all id
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && normal m && (bs.map normal).all id && normal x

theorem headStable (t : Expr) (h : normal t = true) : step t = none := by
  cases t <;> try rfl
  all_goals simp [normal] at h
  all_goals first | exact h.1.1.1 | exact h.1.1

-- The same declaration prefix expands both the source and its type.
def definitions (d : Env) : List (String × Expr) :=
  d.globals.reverse.foldl (fun defs e => match e.source with
    | .definition body => (e.name,expand defs body)::defs
    | _ => defs) []

def expanded (d : Env) (t : Expr) := expand (definitions d) t

-- Only run after a closed request or a whole batch has passed its budget.
-- There are no slots left after expansion, so the usage bound is vacuous.
structure Replay (d : Env) (a t : Expr) where
  fuel : Nat
  term : Expr
  original : Request.check ⟨[],expanded d a⟩ {d with globals := []} (expanded d t) = .ok ()
  computed : norm fuel (expanded d t) = .ok term
  checked : Request.check ⟨[],expanded d a⟩ {d with globals := []} term = .ok ()
  stable : normal term = true

def replay (d : Env) (a t : Expr) (fuel : Nat) : E (Replay d a t) := do
  let goal := Request.mk [] (expanded d a)
  let env := {d with globals := []}
  match src : goal.check env (expanded d t) with
  | .error msg => throw msg
  | .ok _ =>
    match run : norm fuel (expanded d t) with
    | .error msg => throw msg
    | .ok u =>
      if hn : normal u then
        match hu : goal.check env u with
        | .error msg => throw msg
        | .ok _ => return ⟨fuel,u,src,run,hu,hn⟩
      else throw "residual redex"

-- Spend the original frame once, before expanding any executable.
def checkProgram (d : Env) (executable proofs : List Part) (fuel : Nat) : E Unit := do
  discard <| checkBatch d [] (executable ++ proofs)
  for part in executable do
    discard <| replay d part.expected part.term fuel

structure Result (d : Env) (q : Request) (t : Expr) extends Replay d q.expected t where
  closed : q.ctx = []
  input : q.check d t = .ok ()

def Result.target {d : Env} {q : Request} {t : Expr} (_ : Result d q t) := expanded d q.expected

theorem Result.unique {d : Env} {q : Request} {t : Expr} (x y : Result d q t)
    (sameFuel : x.fuel = y.fuel) : x.term = y.term := by
  have h := x.computed
  rw [sameFuel,y.computed] at h
  exact (Except.ok.inj h).symm

def evaluate (d : Env) (q : Request) (t : Expr) (fuel : Nat) : E (Result d q t) := do
  if ctx : q.ctx = [] then
    match h : q.check d t with
    | .error e => throw e
    | .ok _ => return ⟨← replay d q.expected t fuel,ctx,h⟩
  else throw "expected closed request"

#print axioms Result.unique

-- Require explicit constructor evidence at a data boundary. A stuck
-- eliminator cannot stand in for an inhabitant of an empty family.
structure Canonical (d : Env) (id : String) (ix : List Expr) (t : Expr) where
  result : Result d ⟨[],.fam id ix⟩ t
  decl : Family
  found : family d id = .ok decl
  tag : Fin decl.rows.length
  args : List Expr
  form : result.term = .intro id tag.val args

def dataValue (d : Env) (name : String) (ix : List Expr) (t : Expr) (fuel : Nat) :
    E (Canonical d name ix t) := do
  let r ← evaluate d ⟨[],.fam name ix⟩ t fuel
  match h : family d name with
  | .error e => throw e
  | .ok f =>
    match e : r.term with
    | .intro k j args =>
      if eq : k = name then
        if hj : j < f.rows.length then
          return ⟨r,f,h,⟨j,hj⟩,args,by simpa [eq] using e⟩
      throw "invalid data constructor"
    | _ => throw "not a constructor"

theorem emptyBoundary {d : Env} {name : String} {ix : List Expr} {t : Expr} {f : Family}
    (found : family d name = .ok f) (empty : f.rows = []) :
    ¬ Nonempty (Canonical d name ix t) := by
  rintro ⟨v⟩
  have eq := v.found
  rw [found] at eq
  have sameDecl : f = v.decl := Except.ok.inj eq
  have zero : v.decl.rows.length = 0 := by rw [← sameDecl,empty]; rfl
  have bad := v.tag.isLt
  omega

#print axioms headStable
#print axioms emptyBoundary
end UK2

namespace UK2
-- A fragment with arbitrary constructor depth and beta redexes. No
-- typing premise or post-check is needed for termination in this fragment.
inductive Chain : Expr → Prop where
  | base (k j) : Chain (.intro k j [])
  | link (k j) {x} : Chain x → Chain (.intro k j [x])
  | identity (k : String) {x} : Chain x → Chain (.app (.lam .once lin (.fam k []) (.var 0)) x)

theorem chainNormal {t} (h : Chain t) :
    ∃ u bound, normal u = true ∧ ∀ n ≥ bound, norm n t = .ok u := by
  induction h with
  | base k j =>
    refine ⟨.intro k j [],1,by simp [normal],?_⟩
    rintro (_|n) hn
    · omega
    · rfl
  | link k j _ ih =>
    obtain ⟨u,b,ok,ih⟩ := ih
    refine ⟨.intro k j [u],b+1,by simp [normal,ok],?_⟩
    rintro (_|n) hn
    · omega
    · simp [norm,step,ih n (by omega)]; rfl
  | @identity a x hx ih =>
    obtain ⟨u,b,ok,ih⟩ := ih
    refine ⟨u,b+1,ok,?_⟩
    rintro (_|n) hn
    · omega
    · have identity : lift 0 x = x := by
        have aux (t : Expr) (h : Chain t) : lift 0 t = t := by
          induction h with
          | base => simp [lift,mapVars]
          | link k j _ rec => simp [lift,mapVars] at rec ⊢; exact rec
          | identity k _ rec => simp [lift,mapVars] at rec ⊢; exact rec
        exact aux x hx
      simp only [norm,step,subst,mapVars,List.getElem?_cons_zero, Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte]
      rw [identity]
      exact ih n (by omega)
end UK2
#print axioms UK2.chainNormal
