import Yuta.Kernel_FamilyReduction
import Yuta.Kernel_Spending
import Yuta.Kernel_EliminationPreservation
import Yuta.Kernel_ResourcePlans
import Yuta.Kernel_UsageMatrix

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Grant Fits Calls)

open Yuta.Typing (flat SpendsFor ActualsFor AlternativesFor)
open Yuta.Typing.Ordered (found scopeZero asConst)

abbrev Spends (d : Env) := SpendsFor (flat (asSig d)) id (resources d) (TypesWith Listed (asSig d))
abbrev Actuals (d : Env) := ActualsFor (flat (asSig d)) id (resources d) (TypesWith Listed (asSig d))
abbrev Alternatives (d : Env) (g : Ctx) :=
  AlternativesFor (flat (asSig d)) id (resources d) (TypesWith Listed (asSig d)) g 0

theorem Spends.global {d : Env} {g : Ctx} {e i key} (mem : (e,i) ∈ d.globals.zipIdx)
    (name : e.name = key) : Spends d g (.global key) (delta (g.length+i)) := by
  refine SpendsFor.global (e := ⟨asConst e,none⟩) ?_ name
  rw [List.mem_zipIdx_iff_getElem?] at mem ⊢
  simp [flat,asSig,mem]

theorem sourceSlot {d : Env} {s i} (mem : (s,i) ∈ (flat (asSig d)).slots.zipIdx) :
    ∃ e, (e,i) ∈ d.globals.zipIdx ∧ e.name = s.name := by
  rw [List.mem_zipIdx_iff_getElem?] at mem
  simp only [flat,asSig,List.getElem?_map,Option.map_map] at mem
  obtain ⟨entry,at_,rfl⟩ := Option.map_eq_some_iff.mp mem
  exact ⟨entry,List.mem_zipIdx_iff_getElem?.mpr at_,rfl⟩

def Counts (d : Env) (n : Nat) := ∀ {g t p}, infer d n true g t = .ok p → Spends d g t p.use

variable {d : Env} {n : Nat}
theorem countArgs (ih : Counts d n) {g seen bs xs u}
    (ok : checkArgsFrom (fun l => infer d n l g) true seen bs xs = .ok u) :
    Actuals d g (bs.map Binder.mode) xs u :=
  checkArgsFrom_fold ok (fun _ bs xs u => Actuals d g (bs.map Binder.mode) xs u)
    (fun _ => .nil) (fun {_ _ _ _ _ p _} a _ tail => .cons (u := p.use) (fun live => ih (by simpa [live] using a)) tail)

theorem countMethods (ih : Counts d n) {g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n true g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) :
    Alternatives d g key cs (bills plans) := by
  refine mapM_fold ok (fun cs ps => Alternatives d g key cs (bills ps)) .empty ?_
  rintro ⟨⟨row,j⟩,bits,b⟩ _ _ _ one tail
  simp only [bindOK,pureOK] at one
  obtain ⟨_,scope,_,term,_,_,rfl⟩ := one
  exact .branch (scopeZero.mp scope) (ih term) tail

theorem counts (d : Env) (n : Nat) : Counts d n := by
  induction n with
  | zero => intro g t p h; rw [infer] at h; contradiction
  | succ n ih =>
    intro g t p h
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h
    case univ => subst p; exact .univ
    case var =>
      split at h
      · rename_i e
        cases h
        exact .var e
      · contradiction
    case global =>
      split at h
      · rename_i e
        cases h
        have name := List.find?_some e
        have r := Spends.global (g := g) (List.mem_of_find?_eq_some e) (eq_of_beq name)
        have flip : ∀ i, delta i = (fun j => if true && j == i then 1 else 0) := by
          intro i; funext j; simp [delta]; split <;> split <;> first | rfl | grind
        rw [flip] at r
        exact r
      · contradiction
    case pi =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := h
      exact .pi
    case sigma =>
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
      exact .sigma
    case lam k b a t =>
      obtain ⟨_,_,_,_,v,body,_,ok,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,loop,h⟩ := h
        cases h
        refine .lam (ih body) (closed ok) ?_
        intro _ i c found
        have mem : (c,i) ∈ (resources d g).zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
        exact (Usage.absorb_iff ..).mpr <| loopOK (xs := (resources d g).zipIdx) (u := v.use) loop _ mem
      · rename_i notMany
        cases h
        exact .lam (ih body) (closed ok) (by intro eq; simp [eq] at notMany)
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .app (sound d n a) (.computed ty) (ih a) (countArgs ih u)
      · contradiction
    case pack =>
      obtain ⟨_,_,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (.computed ty) (countArgs ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,_,_,e,_,_,_,l,_,r,rfl⟩ := h
        exact .split (sound d n x) (.computed ty) (ih x) (ih e) (closed l) (closed r)
      · contradiction
    case fam =>
      obtain ⟨_,_,_,_,rfl⟩ := h
      exact .fam
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro (found f) row (countArgs ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,_,_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            exact .elim (found f) coverage.1 coverage.2 (ih x) (countMethods ih plans) (chargeBill _)
          · contradiction
        · contradiction
      · contradiction
#print axioms counts
end Yuta.Metatheory
