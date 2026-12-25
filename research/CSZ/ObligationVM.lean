import research.CSZ.Obligation
import research.CSZ.UsageVM
import YutaRun.Case
namespace Obligation
open UsageTrace YutaRun YutaRun.Meaning
variable {n : Nat}

-- Pair also represents frame cons. A skipped slot is inaccessible.
inductive Cargo (n : Nat) where
  | zero
  | ticket (i : Fin n)
  | pair (x y : Cargo n)
  | skip (tail : Cargo n)
  | fn (env : Cargo n)

def bag : Cargo n → Word n
  | .zero => []
  | .ticket i => unit i
  | .pair x y => bag x ++ bag y
  | .skip x | .fn x => bag x

inductive Pick : Cargo n → Nat → Cargo n → Prop where
  | here : bag t = [] → Pick (.pair a t) 0 a
  | next : Pick t i a → Pick (.skip t) (i+1) a
  | past : bag x = [] → Pick t i a → Pick (.pair x t) (i+1) a

inductive Divide : Cargo n → Cargo n → Cargo n → Prop where
  | nil : Divide .zero .zero .zero
  | skip : Divide t l r → Divide (.skip t) (.skip l) (.skip r)
  | left : Divide t l r → Divide (.pair a t) (.pair a l) (.skip r)
  | right : Divide t l r → Divide (.pair a t) (.skip l) (.pair a r)
  | share : bag a = [] → Divide t l r → Divide (.pair a t) (.pair a l) (.pair a r)

variable {f l r o : Cargo n} {g : List Value} {v : Value} {c : Code}

theorem Pick.mass (h : Pick f i o) : bag f = bag o := by
  induction h with
  | here e => simp [bag,e]
  | next _ ih => exact ih
  | past e _ ih => simp [bag,e,ih]

theorem Divide.mass (h : Divide f l r) : Balance (bag f) (bag l) (bag r) := by
  unfold Balance
  induction h with
  | nil => exact .nil
  | skip _ ih => exact ih
  | left _ ih =>
    simp only [bag,List.append_assoc]
    exact List.Perm.append (.refl _) ih
  | @right _ l _ a _ ih =>
    simp only [bag]
    refine (List.Perm.append (.refl (bag a)) ih).trans ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (.refl _)
  | share e _ ih => simpa [bag,e] using ih

-- A certificate for one evaluation. No conservation equation in the rules.
inductive Audit : Cargo n → List Value → Code → Value → Cargo n → Prop where
  | slot : Pick s i a → env[i]? = some x → live x = true → Audit s env (.slot i) x a
  | absent : bag s = [] → Audit s env .absent .absent .zero
  | lam : Audit s env (.lam b body) (.closure b body env) (.fn s)
  | pair : Divide s p q → Audit p env a x u → Audit q env b y w →
      Audit s env (.pair a b) (.pair x y) (.pair u w)
  | app : Divide s p q → Audit p env k (.closure b body d) (.fn cap) →
      Audit q env a x u → live x = b → Audit (.pair u cap) (x::d) body y z →
      Audit s env (.app k a) y z
  | split : Divide s p q → Audit p env a (.pair x y) (.pair u w) →
      Audit (.pair w (.pair u q)) (y::x::env) body z out →
      Audit s env (.split a body) z out

theorem run (h : Audit f g c v o) : Runs g c v := by
  induction h with
  | slot _ e b => exact .slot e b
  | absent => exact .absent
  | lam => exact .lam
  | pair _ _ _ a b => exact .pair a b
  | app _ _ _ e _ k a b => exact .app k a e b
  | split _ _ _ a b => exact .split a b

theorem transfer (h : Audit f g c v o) : (bag f).Perm (bag o) := by
  induction h with
  | slot p _ _ => rw [p.mass]
  | absent e => rw [e]; exact .nil
  | lam => exact .refl _
  | pair d _ _ a b => exact (List.Perm.trans d.mass (a.append b))
  | app d _ _ _ _ k a b =>
    exact List.Perm.trans d.mass (((k.append a).trans List.perm_append_comm).trans b)
  | @split _ _ q _ _ _ _ u w _ _ _ d _ _ a b =>
    refine List.Perm.trans d.mass ((a.append (.refl (bag q))).trans (List.Perm.trans ?_ b))
    simp only [bag,← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (.refl _)

theorem advance {start fresh paid : Word n} (p : Path start fresh paid (bag f))
    (h : Audit f g c v o) : Balance (start ++ fresh) paid (bag o) :=
  List.Perm.trans (conserved p) (List.Perm.append (.refl _) (transfer h))

theorem dispatch {t : YutaCore.Family.Table} {hd : YutaCore.Case.Header t}
    {M : YutaCore.Case.Motive hd} {e : YutaCore.Case.Elim hd M}
    (p : Case.Program e) (x : Case.Packet hd)
    (h : Audit f x.frame (p.code x.slot) v o) :
    (bag f).Perm (bag o) ∧ ∃ k, ∀ j ≥ k, Case.dispatch j p x = .ok v :=
  ⟨transfer h,(run h).eventually⟩

#print axioms transfer
#print axioms dispatch
end Obligation

namespace Obligation.Tests
open UsageTrace YutaRun YutaRun.Meaning
abbrev a : Cargo 2 := .ticket 0
abbrev b : Cargo 2 := .ticket 1
abbrev x := Value.atom .left 9
abbrev y := Value.atom .right 6
abbrev frame := Cargo.pair a (.pair b .zero)
abbrev body := Code.pair (.slot 1) (.slot 0)

example : emit VM.delayed = some (.lam true body) := rfl

-- Capture x. At call time the argument y is in front of the original environment.
theorem applyDelayed :
    Audit frame [x,y] (.app (.lam true body) (.slot 1)) (.pair x y) (.pair a b) :=
  .app (.left (.right .nil)) .lam (.slot (.next (.here rfl)) rfl rfl) rfl
    (.pair (.right (.left (.skip .nil)))
      (.slot (.next (.here rfl)) rfl rfl) (.slot (.here rfl) rfl rfl))

theorem unpack :
    Audit frame [x,y] (.split (.pair (.slot 0) (.slot 1)) (.pair (.slot 0) (.slot 1)))
      (.pair y x) (.pair b a) :=
  .split (.left (.left .nil))
    (.pair (.left (.right .nil)) (.slot (.here rfl) rfl rfl)
      (.slot (.next (.here rfl)) rfl rfl))
    (.pair (.left (.right (.skip (.skip .nil)))) (.slot (.here rfl) rfl rfl)
      (.slot (.next (.here rfl)) rfl rfl))

-- Physical alias, but no right to read x through the closure.
example : Audit (.pair a .zero) [x] (.pair (.lam true (.slot 0)) (.slot 0))
    (.pair (.closure true (.slot 0) [x]) x) (.pair (.fn (.skip .zero)) a) :=
  .pair (.right .nil) .lam (.slot (.here rfl) rfl rfl)

example : Runs [x] (.pair (.slot 0) (.slot 0)) (.pair x x) :=
  .pair (.slot rfl rfl) (.slot rfl rfl)
example : ¬ Audit (.pair a .zero) [x] (.pair (.slot 0) (.slot 0)) (.pair x x)
    (.pair a a) := by
  intro h
  have t := (transfer h).length_eq
  contradiction

-- Returning a closure proves neither that the body is usable nor that it settles.
example : Audit (.pair a .zero) [x] (.lam false .absent)
    (.closure false .absent [x]) (.fn (.pair a .zero)) := .lam
example : ¬ Audit (.pair (.zero : Cargo 2) (.pair a .zero)) [.absent,x]
    .absent .absent .zero := by
  intro h
  have t := (transfer h).length_eq
  contradiction
end Obligation.Tests

namespace Obligation
open UsageTrace YutaRun YutaCore YutaUsage B20
variable {n m : Nat} {f o : Cargo m} {g : List Value} {c : Code} {v : Value}

-- The bridge requires a matching allocation on entry, never on exit.
theorem realized {p : Plan n} {s : Wiring n m} {r : Plan.Images n m}
    {w : Word n} {paid : Word m}
    (a : History (project p) w) (b : Models s r)
    (allocated : Balance (plug s w) paid (bag f))
    (_emit : emit (p.replace r) = some c) (h : Audit f g c v o) :
    (p.replace r).demand = joint paid (bag o) ∧
    ∃ k, ∀ j ≥ k, eval j g c = .ok v := by
  rw [← commutes b a]
  exact ⟨aggregate (List.Perm.trans allocated (List.Perm.append (.refl _) (transfer h))),
    (run h).eventually⟩

theorem arm {t : Family.Table} {hd : YutaCore.Case.Header t}
    {M : YutaCore.Case.Motive hd} {e : YutaCore.Case.Elim hd M}
    (p : YutaRun.Case.Program e) (x : YutaRun.Case.Packet hd)
    {input result : Cargo (ModuleBoundary.Case.face e x.slot).n}
    {paid : Word (ModuleBoundary.Case.face e x.slot).n}
    (entry : (e.arm x.slot).plan.demand = joint paid (bag input))
    (h : Audit input x.frame (p.code x.slot) v result) :
    Budget hd.captures.ctx (joint paid (bag result) ∘ (YutaCore.Case.scope hd x.slot).outer) ∧
    ∃ k, ∀ j ≥ k, YutaRun.Case.dispatch j p x = .ok v := by
  have same : joint paid (bag input) = joint paid (bag result) := by
    have eq : record (bag input) = record (bag result) := by
      have e : Balance (bag input) [] (bag result) := transfer h
      rw [aggregate e]
      funext i
      exact Rig.za _
    unfold joint
    rw [eq]
  rw [← same,← entry]
  exact ⟨(YutaCore.Case.pathBudget e x.slot).2,(run h).eventually⟩

theorem noAlias (i : Fin m) (raw : Value) :
    ¬ Audit (.pair (.ticket i) .zero) [raw] (.pair (.slot 0) (.slot 0)) v o := by
  intro h
  cases h with
  | pair d l r =>
    cases d with
    | left => cases r with | slot h => cases h
    | right => cases l with | slot h => cases h
    | share e => contradiction
#print axioms arm
#print axioms realized
end Obligation

namespace Obligation.Tests
open UsageTrace YutaRun

-- Same checked plan as U8. All its free demand is outstanding.
theorem delayedBridge (z : Value) :
    ∃ c v, ∃ out : Cargo 1, emit VM.delayed = some c ∧
      VM.Loads [z] c v [] ∧
      Audit (.pair (.ticket 0) .zero) [z] c v out ∧
      VM.delayed.demand = joint [] (bag out) ∧ eval 1 [z] c = .ok v := by
  refine ⟨.lam true body,.closure true body [z],.fn (.pair (.ticket 0) .zero),
    rfl,.lam,.lam,?_,rfl⟩
  funext i
  rcases (show i = 0 by omega) with rfl
  apply YutaUsage.Grade.ext
  intro j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl
#print axioms delayedBridge
end Obligation.Tests
