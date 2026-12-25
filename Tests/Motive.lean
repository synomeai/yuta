import YutaRun.Handoff
import Tests.Direct

namespace Tests.Motive
open YutaCore YutaUsage YutaRun YutaRun.Direct YutaRun.Direct.Elim Tests.Direct
open Binary (lin)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

-- M(n) = (F : Nat → Type) → F(n) ⊸ F(n).
def family (a : Term n) : Term n := .pi .many .index a (.univ 0)
def nat : Term 3 := ns.ty (.univ 0)
def motive : Term 4 :=
  .pi .once .index (family (wk nat))
    (.pi .once lin (.app (.var 0) (.var 1)) (.app (.var 1) (.var 2)))
def task : Task natD [] := ⟨.fold,.univ 0,motive⟩
def parent : Term 5 := ns.up.up.make s (.univ 0) [.var 1]
def atF (x : Term n) : Term (n+1) := .app (.var 0) (wk x)

-- Instantiate the child induction hypothesis at the constant family
-- whose value is F(succ child), using no runtime child slot.
def src (wrong : Bool) : Source task := fun j => match j with
  | ⟨0,_⟩ => .lam .once .index (family nat) (.lam .once lin (atF (numeral 0)) (.var 0))
  | ⟨1,_⟩ =>
    let a := wk (wk nat)
    let arg := if wrong then (.var 1 : Term 5) else parent
    let constant : Term 7 := .lam .many .index (wk (wk a)) (wk (wk (atF arg)))
    .lam .once .index (family a) (.lam .once lin (atF parent)
      (.app (.app (.var 2) constant) (.var 0)))

def tab : Table task :=
  match h : prepare 96 task (src false) with
  | .ok v => v
  | .error _ => by contradiction

#guard !(prepare 96 task (src true)).isOk
example : (tab s).code = .lam false (.lam true
    (.app (.app (.slot 2) .absent) (.slot 0))) := rfl
example : (tab s).plan.reads (1 : Fin 5) = false := (tab s).hidden (1 : Fin 5) rfl

def probe (n : Nat) (v : Value) : E Value := do
  let p ← produce 96 task (noFields _) (numeral n)
  let f ← pipeline p tab 96
  eval 96 [f,v] (.app (.app (.slot 0) .absent) (.slot 1))

example : probe 2 x = .ok x := rfl


example : YutaCheck.check 96 (localCtx task s).ctx (src true s) (localCtx task s).result =
    .error (.rejected .mismatch) := rfl

open Meaning
def ActsId (_ f : Value) : Prop :=
  ∃ body cap, f = .closure false (.lam true body) cap ∧
    ∀ v, live v = true → Runs (v::.absent::cap) body v

theorem identityLaw : LocalLaw tab (fun _ => False) ActsId := by
  intro j xs g h arr
  have len : xs.length = (row natD j).length := by
    generalize e : node natD j xs = v at h
    cases h with
    | make i ys size _ _ =>
      obtain ⟨rfl,rfl⟩ := injective e
      exact size
  match j with
  | ⟨0,_⟩ =>
    change xs.length = 0 at len
    have := List.eq_nil_of_length_eq_zero len
    subst xs
    cases arr
    exact ⟨_,.lam,_,_,rfl,fun _ lv => .slot rfl lv⟩
  | ⟨1,_⟩ =>
    change xs.length = 1 at len
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    change Arrange Kind.fold ActsId [(Field.child,v)] _ g at arr
    cases arr with
    | pass e _ => simp at e
    | child _ law rest =>
      cases rest
      obtain ⟨body,cap,rfl,ih⟩ := law
      refine ⟨_,.lam,_,_,rfl,fun w lw => ?_⟩
      exact .app (.app (.slot rfl rfl) .absent rfl .lam) (.slot rfl lw) lw (ih w lw)

theorem allInputs (p : Producer task (fun _ => False)) (v : Value) (lv : live v = true) :
    Eventually (fun n => do
      let f ← pipeline p tab n
      eval n [f,v] (.app (.app (.slot 0) .absent) (.slot 1))) v := by
  obtain ⟨f,⟨body,cap,rfl,h⟩,m,hm⟩ := handoff p ⟨tab,identityLaw⟩
  have ev : Runs [.closure false (.lam true body) cap,v]
      (.app (.app (.slot 0) .absent) (.slot 1)) v :=
    .app (.app (.slot rfl rfl) .absent rfl .lam) (.slot rfl lv) lv (h v lv)
  obtain ⟨k,hk⟩ := ev.eventually
  refine ⟨m+k,fun n hn => ?_⟩
  dsimp only
  rw [hm n (by omega)]
  exact hk n (by omega)

end Tests.Motive
