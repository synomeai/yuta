import research.CSZ.FuturePlan
namespace Future
open YutaRun YutaRun.Meaning YutaRun.Readiness YutaCore YutaUsage Obligation
variable {m : Nat}

theorem branch {t : Family.Table} {hd : YutaCore.Case.Header t}
    {M : YutaCore.Case.Motive hd} {e : YutaCore.Case.Elim hd M}
    (p : YutaRun.Case.Program e) (x : YutaRun.Case.Packet hd)
    {s a} {f : Cargo m}
    (fragment : simple (e.arm x.slot).plan)
    (shape : Checks s (p.code x.slot) a)
    (len : x.frame.length = (YutaCore.Case.scope hd x.slot).size)
    (env : Inventory s x.frame f (charged (YutaCore.Case.scope hd x.slot).ctx)) :
    ∃ v o, Good a v o ∧ (bag f).Perm (bag o) ∧
      ∃ k, ∀ j ≥ k, YutaRun.Case.dispatch j p x = .ok v := by
  obtain ⟨_,_,_,ok,b,r⟩ := checked (e.arm x.slot).checked fragment
    (p.emitted x.slot) shape len env
  exact ⟨_,_,ok,b,r⟩

-- Any finite family of calls. Output ownership is exactly each argument's.
theorem replay {a b : Ty} {body g} {f : Cargo m}
    (fn : Good (.fn a b) (.closure a.on body g) (.fn f)) (free : bag f = [])
    {ι : Type} (xs : ι → Value) (us : ι → Cargo m) (ok : ∀ i, Good a (xs i) (us i)) :
    ∀ i, ∃ y w, Good b y w ∧ (bag (us i)).Perm (bag w) ∧
      ∃ k, ∀ j ≥ k, eval j (xs i::g) body = .ok y := by
  rw [Good] at fn
  obtain ⟨c,d,z,h,e,call⟩ := fn
  cases h; cases e
  intro i
  obtain ⟨_,_,r,k⟩ := call _ _ (ok i)
  have p := Obligation.transfer r
  simp only [bag,free,List.append_nil] at p
  exact ⟨_,_,k,p,(Obligation.run r).eventually⟩

-- No contraction for a nonempty capture.
theorem cannotCopy {a : Cargo m} (ne : bag a ≠ []) :
    ¬ (bag a).Perm (bag (.pair a a)) := by
  intro h
  have t := h.length_eq
  simp [bag] at t
  exact ne t

namespace Tests
abbrev x := Value.atom .left 42
abbrev reuse := Mode.pass .reuse
abbrev dup := Code.pair (.slot 0) (.slot 0)
abbrev gamma := Ctx.bind .nil .index (.univ 1)
def endo (i : Fin n) : Term n := .pi .many lin (.var i) (.var i.succ)
def copyTerm : Term 1 := .lam .many reuse (endo 0)
  (.pack (.sigma reuse reuse (endo 1) (endo 2)) (.var 0) (.var 0))
def copyTy : Term 1 := .pi .many reuse (endo 0) (.sigma reuse reuse (endo 1) (endo 2))
def copyPlan : Plan 1 := .lam reuse (.pack reuse reuse (.var 0) (.var 0))
theorem acceptedCopy : Accepted gamma copyTerm copyTy copyPlan :=
  YutaCheck.sound (fuel := 32) (by rfl)
abbrev arrow := Ty.fn .data .data
abbrev copyShape := Ty.fn arrow (.pair arrow arrow)
#guard (Derive.check 32 (fun _ => .off) copyTerm (.lam true dup) copyShape).toOption.isSome
example : emit copyPlan = some (.lam true dup) := rfl
theorem duplication {z : Cargo m} {v} (l : live v = true) :
    (∃ y o, Audit (.pair z .zero) [v] dup y o) ↔ bag z = [] := by
  constructor
  · rintro ⟨_,_,h⟩
    cases h with
    | pair d a b =>
      cases d with
      | left => cases b with | slot p => cases p
      | right => cases a with | slot p => cases p
      | share e => exact e
  · intro e
    exact ⟨_,_,.pair (.share e .nil) (.slot (.here rfl) rfl l) (.slot (.here rfl) rfl l)⟩

abbrev hold := Code.pair (.slot 1) (.slot 0)
abbrev captured := Value.closure true hold [x]
abbrev cargo := Cargo.fn (.pair (.ticket (0 : Fin 1)) .zero)

-- A projected function can preserve its capture on every single call.
theorem onceGood : Good arrow captured cargo := by
  rw [Good]
  refine ⟨hold,[x],_,rfl,rfl,?_⟩
  intro v u ok
  exact ⟨_,_,.pair (.right (.left .nil)) (.slot (.next (.here rfl)) rfl rfl)
    (.slot (.here rfl) rfl (mode ok)),rfl⟩

theorem lostPermission : ¬ Good copyShape (.closure true dup [.absent])
    (.fn (.pair (.zero : Cargo 1) .zero)) := by
  rw [Good]
  rintro ⟨c,g,f,e,h,k⟩
  cases e; cases h
  obtain ⟨_,_,r,_⟩ := k captured cargo onceGood
  cases r with
  | pair d a b =>
    cases d with
    | left => cases b with | slot p => cases p
    | right => cases a with | slot p => cases p
    | share e => contradiction

-- Restore the missing argument restriction.
theorem copySafe {v} {u : Cargo m} (ok : Good arrow v u) (free : bag u = []) :
    ∃ y w, Audit (.pair u (.pair .zero .zero)) [v,.absent] dup y w ∧
      Good (.pair arrow arrow) y w := by
  have l : live v = true := mode ok
  exact ⟨_,_,.pair (.share free (.share rfl .nil))
    (.slot (.here rfl) rfl l) (.slot (.here rfl) rfl l),_,_,_,_,rfl,rfl,ok,ok⟩

-- Erased binder. The closure moves its one external ticket through the call.
abbrev erasedCall := Code.app (.lam false (.slot 1)) .absent
abbrev scope : Readiness.Scope := fun _ => .data
theorem erased : ∃ v o, Audit (.pair (.ticket (0 : Fin 1)) .zero) [x] erasedCall v o ∧
    Good .data v o :=
  Future.fundamental (s := scope) (.app (a := .off) (.lam (a := .off) (s := scope) (.var (i := 1) rfl)) .absent) rfl
    (.bind rfl (fun _ => rfl) (.nil (fun i => by simp [tail,hits])))

-- An actual checked program produces both the closure and its future contract.
theorem delayed (v : Value) (liveV : live v = true) :
    ∃ y o, Audit (.pair (.ticket (0 : Fin 1)) .zero) [v] (.lam true hold) y o ∧
      Good (.fn .data (.pair .data .data)) y o ∧
      (bag (.pair (.ticket (0 : Fin 1)) .zero)).Perm (bag o) ∧
      ∃ k, ∀ j ≥ k, eval j [v] (.lam true hold) = .ok y := by
  have a : Accepted (.bind .nil lin (.univ 1)) UsageTrace.VM.closedLater
      UsageTrace.VM.delayedType UsageTrace.VM.delayed :=
    YutaCheck.sound (fuel := 16) (by rfl)
  exact checked (s := scope) a ⟨fun _ => rfl,fun _ => ⟨rfl,trivial⟩,fun _ => ⟨rfl,trivial⟩⟩ rfl
    (.lam (a := .data) (s := scope) (.pair (.var (i := 1) rfl) (.var (i := 0) rfl)))
    rfl (.bind liveV (fun _ => ⟨0,rfl,rfl⟩) .nil)
#print axioms delayed
#print axioms lostPermission
end Tests
#print axioms branch
#print axioms replay
end Future

namespace Future.Tests
open YutaCore YutaUsage Obligation YutaRun YutaRun.Readiness
abbrev ghost := Mode.pass .erased
abbrev ctx := Ctx.bind (.bind .nil ghost (.univ 1)) lin (.univ 1)
def duo : Term n := .sigma ghost lin (.univ 1) (.univ 1)
def erasedSource : Term 2 :=
  .app (.lam .once ghost (.univ 1) (.pack duo (.var 0) (.var 1))) (.var 1)
def erasedPlan : Plan 2 :=
  .app ghost (.lam ghost (.pack ghost lin (.var 0) (.var 1))) (.var 1)
def erasedCode := Code.app (.lam false (.pair .absent (.slot 1))) .absent

theorem ghostChecked : Accepted ctx erasedSource duo erasedPlan :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : (erasedPlan.demand 1).get 0 = 1 ∧ (erasedPlan.demand 1).get 1 = 0 ∧
    hits erasedCode 1 = 0 := ⟨rfl,rfl,rfl⟩
abbrev input := Cargo.pair (.ticket (0 : Fin 1)) (.pair .zero .zero)
abbrev types := cons .data (fun _ => Ty.off)
theorem ghostRun :
    ∃ y o, Audit input [x,.absent] erasedCode y o ∧ Good (.pair .off .data) y o ∧
      (bag input).Perm (bag o) ∧ ∃ k, ∀ j ≥ k, eval j [x,.absent] erasedCode = .ok y := by
  have sub : simple erasedPlan :=
    ⟨⟨fun h => by contradiction,fun h => by contradiction,fun _ => ⟨rfl,trivial⟩⟩,
      fun h => by contradiction⟩
  exact checked (s := types) ghostChecked sub rfl
    (.app (a := .off) (.lam (a := .off) (s := types)
      (.pair .absent (.var (i := 1) rfl))) .absent)
    rfl (.bind rfl (fun _ => ⟨0,rfl,rfl⟩)
      (.bind ⟨rfl,rfl⟩ (fun h => (h rfl).elim) .nil))
#print axioms ghostRun
end Future.Tests
