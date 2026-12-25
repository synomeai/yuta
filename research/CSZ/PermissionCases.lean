import research.FrameReview
import research.CSZ.PermissionVM
namespace Permission
open YutaCore YutaUsage YutaRun Obligation Future.Tests
variable {n : Nat}

-- For a successful call, all return tickets are determined before inspecting its result.
theorem result {arg cap out : Cargo n} {x g body y}
    (h : Audit (.pair arg cap) (x::g) body y out) :
    bag out = [] ↔ bag arg = [] ∧ bag cap = [] := by
  have p := Obligation.transfer h
  constructor
  · intro e
    rw [e] at p
    simpa [bag] using List.perm_nil.mp p
  · rintro ⟨l,r⟩
    apply List.perm_nil.mp
    simpa [bag,l,r] using p.symm

-- Structural sharing of source types is a public guarantee, not the contents
-- of a particular environment. Unknown heads receive no positive permission.
def shapeFree : {n : Nat} → Term n → Bool
  | _, .univ _ => true
  | _, .pi k _ _ _ => k == .many
  | _, .sigma b c _ _ =>
      decide (Fits b 0) && decide (Fits c 0)
  | _, _ => false

theorem discard (b : Mode) : decide (Fits b 0) = unrestricted b := by
  obtain ⟨i,rfl⟩ := OriginGrades.modesAll b
  revert i
  decide +kernel

theorem sharing (t : Term n) : shapeFree t = shareable t := by
  cases t <;> first | rfl | simp [shapeFree,shareable,discard]
  rename_i k _ _ _
  cases k <;> rfl

theorem canShare (t : Term n) :
    CanShare t ↔ ∃ z, YutaCore.Path t z ∧ shapeFree z = true := by
  simp only [sharing,CanShare]

-- The ambient budget premise of capture cannot simply be omitted.
example : Capture (.bind .nil Future.lin (.univ 1)) .many
    (.var (0 : Fin 2)) := by
  intro _ i
  have eq : i = 0 := by omega
  subst i
  exact .inr rfl
example : ¬ repeatable (.bind .nil Future.lin (.univ 1)) (.var (0 : Fin 2)) := by
  intro h
  exact (by decide : ¬ Fits Future.lin (0+0)) (h 0)

abbrev plainData := View.data false
abbrev arrowView (k : Calls) := View.fn k plainData plainData
abbrev shared := arrowView .many
abbrev single := arrowView .once
abbrev copyView := View.fn .many shared (.pair shared shared)
abbrev blank : Scope := fun _ => .off

theorem sharedCopy : Checks blank (.lam true dup) copyView := by
  refine Checks.lam (a := shared) (s := blank)
    (.pair (.var (i := 0) rfl) (.var (i := 0) rfl)) (.inl rfl) ?_
  exact fun _ _ _ => rfl

theorem corrected :
    Good copyView (.closure true dup [.absent]) (.fn (.pair (.zero : Cargo 1) .zero)) := by
  have frame : Frame blank [.absent] (.pair (.zero : Cargo 1) .zero)
      (Future.hits (.lam true dup)) :=
    .bind ⟨rfl,rfl⟩ (fun h => (h rfl).elim)
      (.nil (fun i => by simp [Future.hits,Future.tail]))
  obtain ⟨_,_,run,h⟩ := fundamental sharedCopy frame
  cases run
  exact h

theorem heldOnce : Good single captured cargo := by
  rw [Good]
  refine ⟨hold,[x],_,rfl,rfl,fun h => by contradiction,?_⟩
  intro v u ok
  refine ⟨_,_,.pair (.right (.left .nil)) (.slot (.next (.here rfl)) rfl rfl)
    (.slot (.here rfl) rfl (mode ok)),?_⟩
  exact ⟨rfl,fun h => by contradiction⟩

theorem heldNotMany : ¬ Good shared captured cargo := by
  intro h
  have e := free h rfl
  contradiction

theorem noRecovery : ¬ ∃ f : Readiness.Ty → Bool, ∀ t : View, f t.erase = t.free := by
  rintro ⟨f,h⟩
  have a : f shared.erase = false := h single
  have b : f shared.erase = true := h shared
  rw [a] at b
  contradiction

-- Same demand, two accepted public policies. Body alone does not identify the API.
def idTerm (k : Calls) (b : Mode) : Term 1 := .lam k b (endo 0) (.var 0)
def idType (k : Calls) (b : Mode) : Term 1 := .pi k b (endo 0) (endo 1)
theorem admitted (k : Calls) (b : Mode) (h : b = Future.lin ∨ b = reuse) :
    Accepted gamma (idTerm k b) (idType k b) (.lam b (.var 0)) := by
  rcases h with rfl|rfl <;> cases k <;> exact YutaCheck.sound (fuel := 32) (by rfl)
example (b : Mode) (h : b = Future.lin ∨ b = reuse) :
    emit (.lam b (.var 0) : Plan 1) = some (.lam true (.slot 0)) := by
  rcases h with rfl|rfl <;> rfl

-- Erasure and unrestricted use are independent decisions.
example : unrestricted (.pass .erased) = false ∧
    Mode.live (.pass .erased) = false ∧ unrestricted (.pass .ghostReuse) = true ∧
    Mode.live (.pass .ghostReuse) = false := by decide

#print axioms corrected
#print axioms admitted
#print axioms result
end Permission

namespace Permission
open YutaRun YutaCore YutaUsage Obligation Future
variable {m : Nat}

def bundle : List Value → (Nat → Cargo m) → Cargo m
  | [], _ => .zero
  | _::g, r => .pair (r 0) (bundle g (fun i => r (i+1)))

theorem assemble (g : List Value) (s : Permission.Scope) (d : Need) (r : Nat → Cargo m)
    (ok : ∀ i < g.length, Good (s i) (Meaning.read g i) (r i))
    (use : ∀ i < g.length, Local (s i) (d i))
    (out : ∀ i ≥ g.length, d i = 0) :
    Permission.Frame s g (bundle g r) d := by
  induction g generalizing s d r with
  | nil => exact .nil (fun i => out i (Nat.zero_le _))
  | cons x g ih =>
    have h := ok 0 (by simp)
    exact .bind h (localUse h (use 0 (by simp)))
      (ih (Permission.tailTy s) (tail d) (fun i => r (i+1))
        (fun i l => ok (i+1) (by simpa using l))
        (fun i l => use (i+1) (by simpa using l))
        (fun i l => out (i+1) (by simpa using l)))

theorem preparedRun {t : Family.Table} {hd : YutaCore.Case.Header t}
    {M : YutaCore.Case.Motive hd} {e : YutaCore.Case.Elim hd M}
    {I : ModuleBoundary.Interface} (p : YutaRun.Case.Program e)
    (a : ModuleBoundary.Case.Call I e) {k g} {x : YutaRun.Case.Packet hd}
    (ready : YutaRun.Case.prepare k g a = .ok x)
    {s b} (h : Checks s (p.code a.slot) b) (r : Nat → Cargo m)
    (ok : ∀ i < x.frame.length, Good (s i) (Meaning.read x.frame i) (r i))
    (use : ∀ i < x.frame.length, Local (s i) (hits (p.code a.slot) i))
    (out : ∀ i ≥ x.frame.length, hits (p.code a.slot) i = 0) :
    ∃ v w, Good b v w ∧ (bag (bundle x.frame r)).Perm (bag w) ∧
      ∃ fuel, ∀ j ≥ fuel, YutaRun.Case.run j p g a = .ok v := by
  obtain ⟨tag,_,k₁,h₁⟩ := Meaning.prepared a ready
  obtain ⟨v,w,audit,res⟩ := Permission.fundamental h (assemble _ _ _ r ok use out)
  obtain ⟨k₂,h₂⟩ := (Obligation.run audit).eventually
  refine ⟨v,w,res,Obligation.transfer audit,k₁+k₂,fun j hj => ?_⟩
  simp only [YutaRun.Case.run,h₁ j (by omega),bind,Except.bind,YutaRun.Case.dispatch,tag]
  exact h₂ j (by omega)
#print axioms preparedRun
end Permission

namespace Permission
open YutaCore YutaUsage YutaRun ModuleBoundary Future OriginGrades

theorem route {I J : Interface} (f : Component I J) (i : Fin I.n)
    (lin : modes I.ctx i = .pass .linear)
    (codes : Fin J.n → Code)
    (compiled : ∀ j, (modes J.ctx j).live = true →
      emit (f.plan j) = some (codes j) ∧ simple (f.plan j)) :
    ∃ j, modes J.ctx j = .pass .linear ∧ hits (codes j) i.val = 1 ∧
      ∀ k, k ≠ j → (modes J.ctx k).live = true → hits (codes k) i.val = 0 := by
  have count (j : Fin J.n) (on : (modes J.ctx j).live = true) :
      min (hits (codes j) i.val) 2 = rank (((f.plan j).demand i).get 1) := by
    have active : (ceiling J j).get 0 ≠ 0 := by
      change (modes J.ctx j).weight.get 0 ≠ 0
      cases e : modes J.ctx j with
      | index => rw [e] at on; contradiction
      | pass b => cases b <;> decide
    obtain ⟨a,b⟩ := compiled j on
    rw [← capRank,(Future.derive (f.supply j active) a b).2.1 i]
  obtain ⟨j,on,d,other⟩ := FrameReview.liveDestination f i lin
  refine ⟨j,on,?_,?_⟩
  · have h := count j (by rw [on]; rfl)
    rw [d] at h
    change min _ 2 = 1 at h
    omega
  · intro k ne live
    have h := count k live
    rw [other k ne live] at h
    change min _ 2 = 0 at h
    omega

#print axioms route
end Permission
