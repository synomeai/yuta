import Yuta.Ownership_ExecutionPop

/-! Choose where to stop kernel reduction *before* emitting the existing
machine program. A cut carries no new runtime ownership information. -/
namespace Residual
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Memory Generate
open YutaUsage (Grant Fits)

-- Reuse is the only live mode whose substitution may duplicate an input.
-- When it is read, keep the existing shared binding.
def inlineAt (m : Grant) (body : Tree) (i : Nat) : Bool :=
  m != reuse || !body.reads i

def cheap : Tree → Bool
  | .call (.fn _ m _ _ body) _ => inlineAt m body 0
  | .split b c (.pair ..) body => inlineAt b body 1 && inlineAt c body 0
  | _ => false

-- A zero execution bill already certifies the guard. The logical axis can
-- still contain dependencies. Do not invert Tracks in the many case.
theorem unused {d g t body u i} (h : Paid d g t body u)
    (off : (u i).get 1 = 0) (m : Grant) : inlineAt m body i = true := by
  simp [inlineAt,(h.tracks i).1 off]

theorem linearUse {d g t body u i} (h : Paid d g t body u) (fits : Fits linear (u i)) :
    (u i).get 1 = 1 ∧ body.reads i = true := by
  have eq : (u i).get 1 = 1 := by
    have bounds := fits 1
    cases e : (u i).get 1 <;> rw [e] at bounds <;> first | rfl | exact ((by decide : ¬ _) bounds).elim
  exact ⟨eq,(h.tracks i).2 eq⟩

variable {d : Surface.Kernel} {t ty : Expr}

def firstArg : Trees → Tree | .cons x _ => x | .nil => .imm
def restArgs : Trees → Trees | .cons _ xs => xs | .nil => .nil

-- Reuse kernel congruence under constructors, closures and case arms.
-- The expression retains erased arguments, whereas the Tree omits them.
abbrev Change (e : Expr) := {z : Expr // Par e z}

mutual
def sweep (e : Expr) (r : Tree) : Change e :=
  if cheap r then
    match h : Yuta.Term.step e with
    | some z => ⟨z,(headRed h).par⟩
    | none => ⟨e,.same _⟩
  else
    match e,r with
    | .lam k m a t,.fn _ _ _ _ b =>
      let y := sweep t b
      ⟨.lam k m a y.val,.lam (.same _) y.property⟩
    | .app f x,.call g args =>
      let y := sweep f g
      match args with
      | .nil => ⟨.app y.val x,.app y.property (.same _)⟩
      | .cons arg _ =>
        let z := sweep x arg
        ⟨.app y.val z.val,.app y.property z.property⟩
    | .split x m t,.split _ _ a b =>
      let y := sweep x a
      let z := sweep t b
      ⟨.split y.val m z.val,.split y.property (.same _) z.property⟩
    | .pack s x y,.pair b _ args =>
      let l := sweep x (if b.live then firstArg args else .imm)
      let u := sweep y (firstArg (if b.live then restArgs args else args))
      ⟨.pack s l.val u.val,.pack (.same _) l.property u.property⟩
    | .intro k j xs,.node _ _ ms args =>
      let ys := fields xs ms args
      ⟨.intro k j ys.val,.intro ys.property⟩
    | .elim k p m bs x,.dispatch _ a arms =>
      let ys := casesOf bs arms
      let y := sweep x a
      ⟨.elim k p m ys.val y.val,.elim (.same _) ys.property y.property⟩
    | t,_ => ⟨t,.same _⟩
termination_by structural e

def fields : (xs : List Expr) → List Grant → Trees → {ys : List Expr // Pars xs ys}
  | x::xs,m::ms,args =>
    if m.live then
      let y := sweep x (firstArg args)
      let ys := fields xs ms (restArgs args)
      ⟨y.val::ys.val,.cons y.property ys.property⟩
    else
      let ys := fields xs ms args
      ⟨x::ys.val,.cons (.same _) ys.property⟩
  | xs,_,_ => ⟨xs,.same _⟩
termination_by structural xs => xs

def casesOf : (xs : List Expr) → Methods → {ys : List Expr // Pars xs ys}
  | x::xs,.cons _ _ a rest =>
    let y := sweep x a
    let ys := casesOf xs rest
    ⟨y.val::ys.val,.cons y.property ys.property⟩
  | xs,_ => ⟨xs,.same _⟩
termination_by structural xs => xs
end

def choose (ok : d.accepts t ty = true) (whole : Whole d.module.items)
    (e : Expr) (path : Star (Entry d t) e) (fuel : Nat) :
    {r : Tree // Arena.Prepared d t ty r} := by
  let out := deriveAt ok whole e path
  let keep : {r : Tree // Arena.Prepared d t ty r} :=
    ⟨out.val,by obtain ⟨u,_,p⟩ := out.property; exact ⟨whole,ok,e,u,path,p⟩⟩
  match fuel with
  | 0 => exact keep
  | n+1 =>
    let z := sweep e out.val
    if z.val == e then exact keep
    else exact choose ok whole z.val (path.trans (.cons z.property .refl)) n

def compile (d : Surface.Kernel) (t ty : Expr) (fuel := 1) : Option Tree :=
  if h : d.module.items.all (·.body.isSome) then
    if ok : d.accepts t ty then
      some (choose ok (List.all_eq_true.mp h) (Entry d t) .refl fuel).val
    else none
  else none

theorem accepted (d : Surface.Kernel) (t ty : Expr) (fuel : Nat) :
    (compile d t ty fuel).isSome = (generate d t ty).isSome := by
  unfold compile generate
  split <;> first | rfl | split <;> rfl

theorem prepared {fuel r} (hit : compile d t ty fuel = some r) : Arena.Prepared d t ty r := by
  unfold compile at hit
  split at hit
  · split at hit
    · cases hit; exact (choose _ _ _ _ _).property
    · contradiction
  · contradiction

theorem correct {fuel r} (hit : compile d t ty fuel = some r) : Arena.Pop.Correct d t r :=
  Arena.Pop.checkedFrom (prepared hit)

-- The discarded producer is absent *before* lowering, even if its fields
-- are arbitrarily large.
theorem cancel {s x y m b} :
    Yuta.Term.step (.split (.pack s x y) m (lift 2 b)) = some b := by
  have z := dropPrefix [y,x] [] b
  simpa [Yuta.Term.step] using congrArg some z


theorem noChange (d : Surface.Kernel) (t ty : Expr) :
    compile d t ty 0 = generate d t ty := by
  unfold compile generate
  split <;> first | rfl | split <;> rfl

-- The proof of zero runtime demand suffices even for a reusable input.
theorem noDemand {col g body w u b c x y em}
    (p : Paid col g body w u) (l : (u 1).get 1 = 0) (r : (u 0).get 1 = 0) :
    cheap (.split b c (.pair x y em) w) = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨unused p l _,unused p r _⟩

-- Relate the executable optimizer to compiling the residual directly.
theorem oneStep {r e} (gen : generate d t ty = some r) (yes : cheap r = true)
    (step : Yuta.Term.step (Entry d t) = some e) :
    ∃ z, compile d t ty 1 = some z ∧ Compiles d.fams.sig e z.lower.program := by
  unfold generate at gen
  split at gen
  · rename_i h
    split at gen
    · rename_i ok
      cases gen
      have whole := List.all_eq_true.mp h
      have path : Star (Entry d t) e := .cons (headRed step).par .refl
      let out := deriveAt ok whole e path
      obtain ⟨_,_,paid⟩ := out.property
      refine ⟨out.val,?_,_,paid.tree.lower,rfl⟩
      change cheap (deriveAt ok whole (Entry d t) .refl).val = true at yes
      unfold compile
      rw [dite_eq_left h,dite_eq_left ok]
      have eq : (sweep (Entry d t) (deriveAt ok whole (Entry d t) .refl).val).val = e := by
        rw [sweep.eq_def,ite_eq_left yes]
        split <;> rename_i heq <;> rw [step] at heq <;> cases heq <;> rfl
      simp only [choose,out]
      split
      · rename_i same
        have same2 := eq_of_beq same
        rw [eq] at same2
        cases same2; rfl
      · cases eq; rfl
    · contradiction
  · contradiction

theorem noProducer {r s x y m b p} (gen : generate d t ty = some r) (yes : cheap r = true)
    (shape : Entry d t = .split (.pack s x y) m (lift 2 b))
    (body : Compiles d.fams.sig b p) :
    ∃ z, compile d t ty 1 = some z ∧ z.lower.program = p := by
  obtain ⟨z,hit,comp⟩ := oneStep (e := b) gen yes (by rw [shape]; exact cancel)
  exact ⟨z,hit,compiled_unique d.log.tabled.table.2.ready.tidy comp body⟩

#print axioms correct
#print axioms linearUse
#print axioms noProducer
end Residual
