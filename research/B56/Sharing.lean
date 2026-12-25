import research.B56.Stream
namespace B56
open YutaRun (Code Value)
open YutaRun.Meaning (Runs)
open B53 (Term lin many)

def twice (mode : YutaUsage.Mode) (last : Fin 3) : Term 0 :=
  .app (.lam .once mode (.pi .many lin (.ref L) (.ref L))
    (.lam .once lin (.ref L) (.lam .once lin (.ref L)
      (.pack (.sigma lin lin (.ref L) (.ref L)) (.app (.var 2) (.var 1))
        (.app (.var 2) (.var last)))))) worker

def body2 : Code := .pair (.app (.slot 2) (.slot 1)) (.app (.slot 2) (.slot 0))
def shared : Code := .app (.lam true (.lam true (.lam true body2))) binary
def entry2 : Code := .app (.app shared (.slot 0)) (.slot 1)
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem shareCompiled : B54.compile ds (twice many 0) = .ok shared := by
  repeat' first | rfl | (cbv <;> simp)
#guard !(B54.compile ds (twice many 1)).isOk
#guard !(B54.compile ds (twice lin 0)).isOk

theorem twoInputs (a : Seq v xs) (b : Seq u ys) :
    ∃ r t, Runs [v,u] entry2 (.pair r t) ∧
      Seq r (xs.map Nat.succ) ∧ Seq t (ys.map Nat.succ) := by
  let f := Value.closure true loopCode [v,u]
  let g := [u,v,f,v,u]
  have funAt : Runs g (.slot 2) f := .slot rfl rfl
  obtain ⟨r,hr,x⟩ := invoke a funAt (.slot (i := 1) rfl a.live)
  obtain ⟨t,ht,y⟩ := invoke b funAt (.slot (i := 0) rfl b.live)
  refine ⟨r,t,?_,x,y⟩
  refine Runs.app (.app (.app .lam .lam ?_ .lam)
    (.slot (x := v) ?_ a.live) a.live .lam)
    (.slot (x := u) ?_ b.live) b.live (.pair hr ht) <;> rfl

theorem sharedSize : B55.nodes shared = 73 := by rfl
end B56
