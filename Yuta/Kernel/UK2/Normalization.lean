import Yuta.Kernel.UK2.Expansion
import Yuta.Kernel.UK3.Compute

namespace UK3
open UK2

-- A route in the target list was already present in the source.
theorem Pars.source {xs ys} (p : Pars xs ys) {j : Nat} {y} (h : ys[j]? = some y) :
    ∃ x, xs[j]? = some x := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [← p.size] at lt
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem Par.stable {t u} (p : Par t u) (n : normal t = true) : t = u := by
  induction p using Par.rec (motive_2 := fun xs ys _ => (xs.map normal).all id = true → xs = ys) with
  | iota _ bs xs arm path len _ _ _ =>
    obtain ⟨_,e⟩ := bs.source arm
    have h := headStable _ n
    rw [dispatch e path (len.trans xs.size.symm)] at h
    contradiction
  | beta | pair => have h := headStable _ n; contradiction
  | univ | var | global | nil => rfl
  | cons _ _ l r =>
    rename_i k
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at k
    rw [l k.1,r k.2]
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1,r n.2]
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.2,r n.2]
  | pack _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1,r n.1.2,s n.2]
  | split _ _ _ l r s | elim _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1.2,r n.1.2,s n.2]
  | intro _ l | fam _ l => rw [l (by simpa only [normal] using n)]

theorem Star.stable {t u} (p : Star t u) (n : normal t = true) : t = u := by
  induction p with
  | refl => rfl
  | cons l _ ih => cases l.stable n; exact ih n

theorem Join.unique {a b} (p : Join a b) (l : normal a = true) (r : normal b = true) : a = b := by
  obtain ⟨_,u,v⟩ := p
  exact (u.stable l).trans (v.stable r).symm

/-- A certificate about the source itself. It can be produced by any
    reduction strategy and is independent of the checker and its limits. -/
structure NormalForm (source : Expr) where
  term : Expr
  reached : Star source term
  stable : normal term = true

theorem NormalForm.unique {t} (x y : NormalForm t) : x.term = y.term :=
  (confluence x.reached y.reached).unique x.stable y.stable

end UK3

namespace UK2
open Expr

-- Only run after a closed request or a whole batch has passed its budget.
-- There are no slots left after expansion, so the usage bound is vacuous.
structure Replay (d : Env) (a t : Expr) extends UK3.NormalForm (expanded d t) where
  original : Request.check ⟨[],expanded d a⟩ {d with globals := []} (expanded d t) = .ok ()
  checked : Request.check ⟨[],expanded d a⟩ {d with globals := []} term = .ok ()

def replay (d : Env) (a t : Expr) (fuel : Nat) : E (Replay d a t) := do
  let goal := Request.mk [] (expanded d a)
  let env := {d with globals := []}
  match src : goal.check env (expanded d t) with
  | .error msg => throw msg
  | .ok _ =>
    match run : computeAt fuel (expanded d t) with
    | .error msg => throw msg
    | .ok u =>
      if hn : normal u then
        match hu : goal.check env u with
        | .error msg => throw msg
        | .ok _ => return ⟨⟨u,UK3.Compute.star run,hn⟩,src,hu⟩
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

theorem Result.unique {d : Env} {q : Request} {t : Expr} (x y : Result d q t) :
    x.term = y.term :=
  x.toNormalForm.unique y.toNormalForm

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
    ∃ u, normal u = true ∧ UK3.Star t u := by
  induction h with
  | base k j => exact ⟨_,by simp [normal],.refl⟩
  | link k j _ ih =>
    obtain ⟨u,n,p⟩ := ih
    exact ⟨.intro k j [u],by simp [normal,n],p.map (fun x => .intro k j [x])
      (fun e => .intro (.cons e .nil))⟩
  | identity k _ ih =>
    obtain ⟨u,n,p⟩ := ih
    refine ⟨u,n,.cons (.beta (.same _) (.same _)) ?_⟩
    simpa [subst,mapVars,UK3.lift_zero] using p
end UK2
#print axioms UK2.chainNormal
