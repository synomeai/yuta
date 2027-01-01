import Yuta.Kernel_TotalPrograms
import Yuta.Kernel_ExecutionSafety
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory.Termination
open Yuta.Term

-- Successful checks certify a sufficient fragment. A negative answer
-- (including exhausted traversal depth) says nothing about divergence.
def templateOK : Nat → Expr → Bool
  | 0,_ => false
  | _+1,.var _ | _+1,.univ _ => true
  | n+1,.pi _ _ a b | n+1,.sigma _ _ a b | n+1,.lam _ _ a b =>
      templateOK n a && templateOK n b
  | n+1,.pack s x y => templateOK n s && templateOK n x && templateOK n y
  | n+1,.fam _ xs | n+1,.intro _ _ xs => xs.all (templateOK n)
  | _,_ => false

theorem templateSound {n t} (p : templateOK n t = true) : Template t := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    have fields : ∀ xs : List Expr, xs.all (templateOK n) = true → Templates xs := by
      intro xs
      induction xs with
      | nil => intro _; exact .nil
      | cons x xs rec =>
        intro h
        simp only [List.all_cons,Bool.and_eq_true] at h
        exact .cons (ih h.1) (rec h.2)
    cases t <;> try contradiction
    case var => exact .var
    case univ => exact .univ
    case intro => exact .intro (fields _ (by simpa only [templateOK] using p))
    case fam => exact .fam (fields _ (by simpa only [templateOK] using p))
    case pack =>
      simp only [templateOK,Bool.and_eq_true] at p
      exact .pack (ih p.1.1) (ih p.1.2) (ih p.2)
    all_goals
      simp only [templateOK,Bool.and_eq_true] at p
      constructor <;> first | exact ih p.1 | exact ih p.2

def methodOK (n : Nat) : Nat → Expr → Bool
  | 0,t => templateOK n t
  | i+1,.lam _ _ a t => templateOK n a && methodOK n i t
  | _,_ => false

theorem methodSound {n i t} (p : methodOK n i t = true) : Method i t := by
  induction i generalizing t with
  | zero => exact .body (templateSound (by simpa only [methodOK] using p))
  | succ i ih =>
    cases t <;> try contradiction
    simp only [methodOK,Bool.and_eq_true] at p
    exact .bind (templateSound p.1) (ih p.2)

def branchesOK (n : Nat) (p : Routes) (bs : List Expr) :=
  p.length == bs.length && (p.zip bs).all fun z => methodOK n (width z.1) z.2

theorem branchesSound {n p bs} (h : branchesOK n p bs = true) : MethodsByShape p bs := by
  intro j bits arm route found
  exact methodSound (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 _
    (List.mem_of_getElem? (zipAt route found)))

def fieldsOK (go : Expr → Bool) (n : Nat) : List Bool → List Expr → Bool
  | [],[] => true
  | b::bs,x::xs => (if b then go x else direct n x) && fieldsOK go n bs xs
  | _,_ => false

def treeOK (key : String) (p : Routes) (bs : List Expr) : Nat → Expr → Bool
  | 0,_ => false
  | n+1,.intro k j xs =>
    match p[j]?, bs[j]? with
    | some bits,some _ => key == k && fieldsOK (treeOK key p bs n) n bits xs
    | _,_ => false
  | _,_ => false

theorem treeSound {key p bs n t} (h : treeOK key p bs n t = true) : Tree key p bs t := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    cases t <;> try contradiction
    case intro k j xs =>
      rw [treeOK] at h
      split at h
      · rename_i bits arm path found
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨rfl,ok⟩ := h
        refine .node path found ?_
        clear path found
        induction bits generalizing xs with
        | nil => cases xs <;> first | exact .nil | contradiction
        | cons b bits rec =>
          cases xs with
          | nil => contradiction
          | cons x xs =>
            cases b <;> simp only [fieldsOK,Bool.and_eq_true,Bool.false_eq_true,ite_false,ite_true] at ok
            · exact .plain (directTotal ok.1) (rec xs ok.2)
            · exact .recur (ih ok.1) (rec xs ok.2)
      · contradiction

def certifies (n : Nat) (t : Expr) :=
  match t with
  | .elim key p _ bs x => branchesOK n p bs && treeOK key p bs n x
  | _ => direct n t

theorem certified {n t} (ok : certifies n t = true) : Total t := by
  unfold certifies at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    exact (recursiveTotal _ (branchesSound ok.1).arms (treeSound ok.2)).2
  · exact directTotal ok

theorem certifiedSafety {d q t n} (ok : Request.check q d t = .ok ())
    (shape : certifies n t = true) :
    ∃ w i before after, normal w = true ∧ (∀ j ≥ i, computeAt j t = .ok w) ∧
      Yuta.Typing.Types (asSig d) q.ctx w q.expected ∧ q.measure d t true = .ok before ∧
      Spends d q.ctx w after ∧ Within after before ∧ InBudget (resources d q.ctx) after :=
  Execution.totalSafety ok (certified shape)

#print axioms certifiedSafety
end Yuta.Metatheory.Termination

namespace Yuta.Metatheory.Termination
open Yuta.Term

-- Discharge the termination premise on the expanded source. Only the
-- observation itself depends on there being a first-order data image.
theorem certifiedExecution {d a t n} (ok : Request.check ⟨[],a⟩ d t = .ok ())
    (shape : certifies n (expanded d t) = true) :
    ∃ w i, normal w = true ∧ Yuta.Typing.Types (asSig {d with globals := []}) [] w (expanded d a) ∧
      (∀ j ≥ i, computeAt j (expanded d t) = .ok w) ∧
      ∀ k v, Yuta.Observation.payload d k w = .ok v → ∀ budget ≥ max i k, ∀ compiler,
        Dynamic.Ready d a t compiler → Dynamic.hybrid d a t compiler budget = .ok v := by
  obtain ⟨w,i,nf,h⟩ := (certified shape).expandedComputes ok
  have e := h i (Nat.le_refl _)
  exact ⟨w,i,nf,Delta.expandedNorm ok e,h,fun _ _ p _ le =>
    Execution.hybridResult ok _ (h _ (by omega)) p (by omega)⟩

#print axioms certifiedExecution
end Yuta.Metatheory.Termination

namespace Yuta.Metatheory.Canonical
open Yuta.Term
variable {d : Env} {t : Expr}
-- Consistency for the terms admitted by the termination certificate.
theorem certifiedEmpty {key ix n} {f : Family} (found : family d key = .ok f) (empty : f.rows = [])
    (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ()) :
    Termination.certifies n (expanded d t) = false := by
  cases h : Termination.certifies n (expanded d t) with
  | false => rfl
  | true =>
    obtain ⟨u,nf,path⟩ := Termination.certified h
    rw [emptyUnreachable found empty ok path] at nf
    contradiction
#print axioms certifiedEmpty
end Yuta.Metatheory.Canonical
