import research.B53.Examples
import YutaRun.Machine

namespace ExecutionReview.Interface
open B53 B53.Examples

-- Keep a callable body to distinguish suspension from a missing value.
def outer (m : YutaUsage.Mode) : Term 0 :=
  .lam .once m N (.lam .once lin N (.var 0))
def output (t : Term 0) : Option Code :=
  match checked [natK.decl] t with
  | .ok a => some a.code
  | .error _ => none
def abi (t : Term 0) : Option Bool :=
  match checked [natK.decl] t with
  | .ok a => match a.ty with
    | .pi _ m _ _ => some m.live
    | _ => none
  | .error _ => none

def common : Code := .lam (.lam (.var 0))
theorem sameBody :
    output (outer .index) = some common ∧ output (outer many) = some common ∧
    abi (outer .index) = some false ∧ abi (outer many) = some true :=
  by
    have u : YutaUsage.Fits lin 1 := by decide
    have v : YutaUsage.Fits many 0 := by decide
    have w : YutaUsage.Fits .index 0 := by decide
    have e : natK.slot = 0 := rfl
    simp [abi,output,outer,checked,infer,N,valid,level,checkMode,bindUse,reduce,sweep,u,v,w,e]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem cannotRecover :
    ¬ ∃ f : Code → Bool, ∀ t c, output t = some c → abi t = some (f c) := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,u,v⟩ := sameBody
  have w := (h _ _ a).trans (h _ _ b).symm
  rw [u,v] at w
  contradiction

-- Even restricted to callable terms: no choice of a live flag fits both.
theorem noFlag (f : Code → Bool) :
    f common ≠ YutaUsage.Mode.index.live ∨ f common ≠ many.live := by
  cases f common <;> decide

-- A type, a program returning a type, and a skipped argument are different
-- roles. Here the same code shape arises for two distinct source calls.
def callType (m : YutaUsage.Mode) : Term 0 :=
  .app (.lam .once m (.univ 1) (.lam .once lin N (.var 0))) (.univ 0)
def skipped (m : YutaUsage.Mode) : Bool :=
  match output (callType m) with
  | some (.app (.lam (.lam (.var 0))) .skip) => true
  | _ => false
#guard skipped .index && skipped many
#guard match output (.univ 0) with | some .skip => true | _ => false

def applyTwice (m : YutaUsage.Mode) : Term 0 := .app (.app (outer m) (num 4)) (num 7)
#guard (expect [natK.decl] (applyTwice .index) N (num 7)).isOk
#guard (expect [natK.decl] (applyTwice many) N (num 7)).isOk

namespace Target
def body : YutaRun.Code := .lam true (.slot 0)
def invoke (live : Bool) (arg : YutaRun.Code) : YutaRun.Code :=
  .app (.lam live body) arg
theorem distinguish :
    YutaRun.eval 4 [] (invoke true .absent) = .error "missing runtime argument" ∧
    YutaRun.eval 4 [] (invoke false .absent) = .ok (.closure true (.slot 0) [.absent]) ∧
    YutaRun.eval 4 [] (invoke false body) = .error "unexpected runtime argument" ∧
    YutaRun.eval 4 [] (invoke true body) = .ok (.closure true (.slot 0) [.closure true (.slot 0) []]) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A live token can represent a data-less argument, if the interface agrees.
def token : YutaRun.Code := .pair .absent .absent
theorem unitPass : YutaRun.eval 4 [] (invoke true token) =
    .ok (.closure true (.slot 0) [.pair .absent .absent]) := rfl
end Target
end ExecutionReview.Interface

namespace ExecutionReview.Account
open YutaCore YutaUsage YutaRun

-- Different source contracts. The erased result cannot authenticate either.
def lin := Mode.pass .linear
def g (b : Mode) : Ctx 1 := .bind .nil b (.univ 1)
def shape (b : Mode) : YutaCore.Term 1 :=
  .sigma b lin (.univ 1) (.pi .once lin (.univ 1) (.univ 1))
def pack (b : Mode) : YutaCore.Term 1 :=
  .pack (shape b) (.var 0) (.lam .once lin (.univ 1) (.var 0))
def ghost : Plan 1 := .pack (.pass .erased) lin (.var 0) (.lam lin (.var 0))
def index : Plan 1 := .pack .index lin .missing (.lam lin (.var 0))

theorem acceptedGhost : Accepted (g (.pass .erased)) (pack (.pass .erased))
    (shape (.pass .erased)) ghost := YutaCheck.sound (fuel := 64) (by rfl)
theorem acceptedIndex : Accepted (g .index) (pack .index) (shape .index) index :=
  YutaCheck.sound (fuel := 64) (by rfl)

theorem distinct : emit ghost = some (.pair .absent (.lam true (.slot 0))) ∧
    emit index = emit ghost ∧ (ghost.demand 0).get 0 = 1 ∧ (index.demand 0).get 0 = 0 ∧
    (ghost.demand 0).get 1 = 0 ∧ (index.demand 0).get 1 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end ExecutionReview.Account
