import K97.Refinement
namespace Yuta.K97
open K96
variable {I : Type}

-- One shared bit selects the physical order of both slots on every page.
structure Packed (I : Type) where
  phase : Bool
  raw : Heap I Page

def order (b : Bool) (p : Page) := if b then p.swap else p
def view (s : Packed I) := project (order s.phase) s.raw
def route (b : Bool) (k : Bool) := if b then !k else k

def rotate (h : Heap I Page) := project Prod.swap h

theorem unrotate (b : Bool) (h : Heap I Page) :
    project (order (!b)) (rotate h) = project (order b) h := by
  funext i; cases b <;> cases e : h i <;> simp [project,rotate,order,e]

variable [DecidableEq I]

-- Reads use the shared directory. A commit rewrites even unrelated pages.
def packed : Machine I (Packed I) := fun s c => do
  let p ← s.raw c.1
  match c.2 with
  | .read k => return (some (.found (atKey p (route s.phase k))),s)
  | .put _ _ false => return (none,s)
  | .put k v true =>
    let h := writeAt s.raw c.1 (update p (route s.phase k) v)
    return (some .written,⟨!s.phase,rotate h⟩)

theorem packedCorrect : Refines (packed (I := I)) (act standard) view := by
  rintro ⟨b,h⟩ ⟨i,x⟩
  have upd (p : Page) (k v : Bool) :
      writeAt (project (order b) h) i (update (order b p) k v) =
      project (order b) (writeAt h i (update p (route b k) v)) := by
    funext j
    by_cases e : j = i
    · cases b <;> cases k <;> simp [project,writeAt,e,order,route,update]
    · simp [project,writeAt,e]
  have read (p : Page) (k : Bool) : atKey (order b p) k = atKey p (route b k) := by
    cases b <;> cases k <;> rfl
  have lookup : project (order b) h i = (h i).map (order b) := rfl
  cases e : h i with
  | none => simp [packed,view,act,lookup,e]
  | some p =>
    have same : writeAt (project (order b) h) i (order b p) = project (order b) h := by
      funext j; by_cases ex : j = i <;> simp [writeAt,ex,lookup,e]
    cases x with
    | read k => simp [packed,view,act,lookup,e,standard,spec,read,same]
    | put k v ok => cases ok <;>
        simp [packed,view,act,lookup,e,standard,spec,unrotate,upd,same]

def one (i : I) (q : Request) : Client I Outcome := .ask (i,q) fun r => .ret r

theorem localSpec (i : I) (p : Page) (q : Request) :
    Triple standard (one i q) (fun h => h = writeAt (fun _ => none) i p)
      (fun l r t => l = [((i,q),r)] ∧ r = (spec p q).1 ∧
        t = writeAt (fun _ => none) i (spec p q).2) := by
  rintro _ rfl
  refine ⟨[((i,q),(spec p q).1)],(spec p q).1,_,?_,rfl,rfl,rfl⟩
  refine (execAsk standard (i,q) (fun r => .ret r) _).trans ?_
  have eq : ∀ x y : Page, writeAt (writeAt (fun _ => none) i x) i y =
      writeAt (fun _ => none) i y := by
    intro x y; funext j; by_cases e : j = i <;> simp [writeAt,e]
  have get : writeAt (fun _ => none) i p i = some p := by simp [writeAt]
  simp only [act,standard,get,Option.bind_eq_bind,Option.bind,Option.pure_def,eq]
  rfl

-- Public ownership may be split even though raw pages cannot be framed.
theorem packedFrame (i : I) (p : Page) (q : Request) (F : Assertion I Page)
    (s : Packed I) (pre : star (fun h => h = writeAt (fun _ => none) i p) F (view s)) :
    ∃ l r t, eval packed (one i q) s = some (l,r,t) ∧
      star (fun h => l = [((i,q),r)] ∧ r = (spec p q).1 ∧
        h = writeAt (fun _ => none) i (spec p q).2) F (view t) :=
  transport packedCorrect (localSpec i p q) F s pre

def corrupt : Device Page := fun p _ => some (none,p.swap)

theorem localityInsufficient :
    ¬ Refines (act (I := Nat) corrupt) (act standard) id := by
  intro bad
  have h := bad (fun _ => some (none,some false)) (0,.put false true false)
  have e := congrArg (fun z => z.bind fun t => t.2 0) h
  contradiction

end Yuta.K97
