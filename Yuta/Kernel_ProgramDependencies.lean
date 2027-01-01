import Yuta.Kernel_ProgramMeaning
import Yuta.Kernel_IncrementalQuery
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.ProgramEvaluation.Increment
open Yuta.Term Yuta.Observation

-- A conservative footprint of a fixed, expanded term. Include all branches,
-- but never inspect a motive, annotation or the body of an unrelated export.
def keys : Expr → List String
  | .intro k _ xs => k :: (xs.map keys).flatten
  | .lam _ _ _ t => keys t
  | .app a b => keys a ++ keys b
  | .elim k _ _ bs x => k :: keys x ++ (bs.map keys).flatten
  | _ => []

def Matches (d e : Env) (t : Expr) := ∀ k ∈ keys t, family d k = family e k

private theorem mapEq {α β : Type} {xs : List α} {f g : α → E β}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem peelKeys {bs t u} (h : peel bs t = .ok u) : keys u = keys t := by
  induction bs generalizing t with
  | nil => cases h; rfl
  | cons b bs ih =>
    cases t <;> try contradiction
    case lam k m a t =>
      rcases YutaUsage.Calls.eq_once_or_many k with rfl | rfl <;> try contradiction
      simp only [peel] at h
      split at h
      · rw [keys]; exact ih h
      · contradiction

private theorem kept {k : String} {x : Expr} {fs : List Field} {xs : List Expr}
    (h : x ∈ retained ((fs.zip xs).map fun (b,y) => ((b.binding k).mode,y))) : x ∈ xs := by
  simp only [retained,List.mem_flatMap,List.mem_map] at h
  obtain ⟨_,⟨⟨b,y⟩,m,rfl⟩,h⟩ := h
  simp only [visible] at h
  split at h
  · cases List.mem_singleton.mp h
    exact (List.of_mem_zip m).2
  · contradiction

variable {d e : Env}

theorem genEq (n : Nat) (g : List Bool) (t : Expr) (h : Matches d e t) :
    gen d n g t = gen e n g t := by
  induction n generalizing g t with
  | zero => rfl
  | succ n ih =>
    cases t <;> try rfl
    case app a b =>
      cases a <;> try rfl
      case lam _ _ _ body =>
        have l : Matches d e body := fun k m => h k (by simp [keys,m])
        have r : Matches d e b := fun k m => h k (by simp [keys,m])
        simp only [gen,ih _ _ l,ih _ _ r]
    case intro k j xs =>
      have all (fs : List Field) :
          (retained ((fs.zip xs).map fun (b,y) => ((b.binding k).mode,y))).mapM (gen d n g) =
          (retained ((fs.zip xs).map fun (b,y) => ((b.binding k).mode,y))).mapM (gen e n g) := by
        apply mapEq
        intro x mem
        apply ih
        intro s hs
        apply h; rw [keys]; exact (List.mem_cons_of_mem k (List.mem_flatten.mpr
          ⟨keys x,List.mem_map.mpr ⟨x,kept mem,rfl⟩,hs⟩))
      simp only [gen,h k (by simp [keys]),all]
    case elim k bits m bs x =>
      have l : Matches d e x := fun s hs => h s (by simp [keys,hs])
      have arms (rows : List Row) :
          (rows.zip (bits.zip bs)).mapM (Meaning.generateArm d n g k m) =
          (rows.zip (bits.zip bs)).mapM (Meaning.generateArm e n g k m) := by
        apply mapEq
        rintro ⟨row,r,b⟩ mem
        have hb := (List.of_mem_zip (List.of_mem_zip mem).2).2
        simp only [Meaning.generateArm,Bind.bind,Except.bind]
        cases branchScope k row r m with
        | error => rfl
        | ok s =>
          simp only
          cases eq : peel s.ctx.reverse b with
          | error => rfl
          | ok u =>
            have hu : Matches d e u := by
              intro name hn
              rw [peelKeys eq] at hn
              apply h
              simp only [keys,List.mem_append,List.mem_cons,List.mem_flatten,List.mem_map]
              grind
            simp only [ih _ _ hu]
      unfold Meaning.generateArm Meaning.routes at arms
      simp only [gen,h k (by simp [keys]),ih _ _ l,arms]

theorem compileEq (n : Nat) (t : Expr) (h : Matches d e t) :
    compile d n t = compile e n t := by
  cases t <;> try rfl
  case lam k b a body =>
    have hb : Matches d e body := fun name mem => h name (by rw [keys]; exact mem)
    simp only [compile,genEq n _ body hb]

def reads : List String → Q String (Bool × Family) Unit
  | [] => .done ()
  | k::ks => .ask k fun _ => reads ks

def table (d : Env) (k : String) := d.families.lookup k

theorem traceEq (ks : List String) (h : Q.Agrees (table e) ((reads ks).run (table d)).2) :
    ∀ k ∈ ks, family d k = family e k := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    simp only [reads,Q.run,Q.Agrees,List.mem_cons] at h
    intro k mem
    rcases List.mem_cons.mp mem with rfl | t
    · have eq : e.families.lookup k = d.families.lookup k := h _ (.inl rfl)
      simp only [family,eq]
    · exact ih (fun i m => h i (.inr m)) _ t

def registry (i : Input) : Env := {families := i.families,data := i.data}

-- Reissue a generator certificate only. The new source, law obligations,
-- receiver and aggregate budget still go through the project verifier.
def retarget (x : Entry Yuta.ProgramEvaluation.compile) (j : Input) : Option (Entry Yuta.ProgramEvaluation.compile) := do
  guard (x.key.name == j.name && x.key.provider == j.provider &&
    x.key.dom == j.dom && x.key.cod == j.cod)
  if body : x.key.body == j.body then
    if fuel : x.key.fuel = j.fuel then
      let log := ((reads (keys j.body)).run (table (registry x.key))).2
      if ok : log.all (fun a => decide (table (registry j) a.1 = a.2)) then
        have eq : Matches (registry x.key) (registry j) j.body :=
          traceEq _ (by simpa only [Q.Agrees,List.all_eq_true,decide_eq_true_eq,log] using ok)
        return ⟨j,x.code,by
          have valid := x.valid
          change Yuta.ProgramEvaluation.compile (registry x.key) x.key.fuel x.key.body = _ at valid
          rw [eq_of_beq body,fuel,compileEq _ _ eq] at valid
          exact valid⟩
  none

variable {verify : Source → E Yuta.ProjectChecking.Project}

def adapt (old : Cache verify Yuta.ProgramEvaluation.compile) (s : Source) (fuel : Nat) : Cache verify Yuta.ProgramEvaluation.compile :=
  match resolve s old.source with
  | .error _ => old
  | .ok receipt =>
    let jobs := inputs receipt.project fuel
    ⟨some ⟨s,receipt⟩, jobs.filterMap fun j => old.entries.findSome? (retarget · j)⟩

theorem adaptedExact (old : Cache verify Yuta.ProgramEvaluation.compile) (s : Source) (r : Receiver ε) (fuel : Nat) :
    (incremental Yuta.ProgramEvaluation.compile (adapt old s fuel) s r fuel).map (·.report.results) =
      rebuild verify Yuta.ProgramEvaluation.compile s r fuel :=
  exact _ _ _ _

theorem cachedRun (x : Entry Yuta.ProgramEvaluation.compile) {k b a body}
    (fn : x.key.body = .lam k b a body) (i : Nat) (v : View) :
    Yuta.ProgramEvaluation.run x.code i v = Meaning.interpret (registry x.key) i [some v] body := by
  have h := x.valid
  change Yuta.ProgramEvaluation.compile (registry x.key) x.key.fuel x.key.body = _ at h
  rw [fn] at h
  exact Meaning.compileSound h i v

#print axioms genEq
#print axioms adaptedExact
#print axioms cachedRun
end Yuta.ProgramEvaluation.Increment

namespace Yuta.ProgramEvaluation.Increment
open Yuta.Term Yuta.Metatheory

-- Ordered witness composition. Rechecking each answer is idempotent, while
-- spending the same linear slot twice changes its budget. Do not quotient
-- the usage component by duplicate elimination.
structure Audit (K V : Type) where
  demand : Uses
  trace : Q.Trace K V

namespace Audit
variable {K V : Type}

def append (x y : Audit K V) : Audit K V :=
  ⟨plus x.demand y.demand,x.trace ++ y.trace⟩

theorem assoc (x y z : Audit K V) :
    (x.append y).append z = x.append (y.append z) := by
  simp [append,plusAssoc,List.append_assoc]

theorem agree (x y : Audit K V) (w : Q.World K V) :
    Q.Agrees w (x.append y).trace ↔ Q.Agrees w x.trace ∧ Q.Agrees w y.trace := by
  simp only [Q.Agrees,append,List.mem_append]
  grind

theorem duplicate (w : Q.World K V) (x : Audit K V) (i : Nat) (one : x.demand i = 1) :
    (Q.Agrees w (x.append x).trace ↔ Q.Agrees w x.trace) ∧
    (x.append x).demand i ≠ x.demand i := by
  rw [agree,and_self]
  refine ⟨Iff.rfl,?_⟩
  change x.demand i + x.demand i ≠ x.demand i
  rw [one]
  intro eq
  have impossible : YutaUsage.Q.many = YutaUsage.Q.once := congrArg (fun d : YutaUsage.D => d.get 0) eq
  contradiction

-- The segment's theorem already covers the budget. Carry the dependency
-- replay condition alongside it without assuming the trace is complete.
theorem combined {d g ps qs} (x : Yuta.ProjectChecking.Segment d g ps) (y : Yuta.ProjectChecking.Segment d g qs)
    (tx ty : Q.Trace K V) (w : Q.World K V) :
    let a := append ⟨x.demand,tx⟩ ⟨y.demand,ty⟩
    (Q.Agrees w a.trace ∧ ps ++ qs ≠ [] ∧ InBudget (resources d g) a.demand) ↔
      (Q.Agrees w tx ∧ Q.Agrees w ty) ∧ ∃ b, checkBatch d g (ps ++ qs) true = .ok b := by
  dsimp only
  rw [agree,(x.append y).accepted]
  rfl

#print axioms combined
#print axioms duplicate
end Audit
end Yuta.ProgramEvaluation.Increment
