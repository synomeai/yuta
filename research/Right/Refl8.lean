import research.Right.Retry6
import Yuta.Surface.Coverage

/-! Extracts omits the name condition provided by Knows and Program.names. -/
namespace Right.Refl8
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3 (s θ)
open Waiting3.Example (nm N z)
open Retry6 (marks)

def decl : FnDecl := {pos := {},name := "refl",law := false,out := some (nm "N"),body := some (nm "Z")}
def info : FnInfo := ⟨"M.refl",[],false,N⟩
def entry : FnEntry := {decl,scope := ["M"],state := .done info}
def v : View := {w := {fns := [("M.refl",entry)]},mods := ["M"], all := [{pos := {},name := "M",role := .library,items := [.fn decl]}]}
def c : Case := {env := {}}
def src := Syn.call {} (nm "refl") []
def target := Expr.global "M.refl"

theorem plain : Plain "M.refl" := by
  refine ⟨?_,?_,?_⟩ <;> intro n h <;>
    have := congrArg String.toList h <;> simp [freshName,partName,waitName] at this

theorem named : Names v "refl" info :=
  ⟨"M",decl,"M.refl",entry,by cbv,.head _,rfl,by cbv⟩

theorem here : Here s marks Plain θ v c := by
  have known : Known v c.env.families := by
    refine ⟨fun _ _ _ h => (by cases h),fun _ _ h => (by cases h),fun _ _ _ h => (by cases h),
      sortedView (by cbv),fun _ h => (by cases h),fun _ h => (by cases h),fun _ _ _ h => (by cases h),
      fun _ i => (by cases i),?_⟩
    intro k e f i h
    cases List.mem_singleton.mp i
    cases h
    exact ⟨plain,trivial⟩
  refine ⟨⟨known,fun _ h => h,fun i h => (h.1 i rfl).elim,fun i h => (h.2.1 i rfl).elim,
    fun _ i => (by cases i),fun _ i => (by cases i),fun _ i => (by cases i),fun _ i => (by cases i),
    ⟨fun i h => (h.2.2 i rfl).elim,fun _ i => (by cases i),fun _ i => (by cases i)⟩,
    fun _ i => (by cases i)⟩,?_,?_⟩
  · refine ⟨⟨Kept3.good.right.names,fun _ _ h => (by cases h),fun _ _ _ h => (by cases h),
      fun _ i => (by cases i),?_⟩,fun _ i => (by cases i),fun _ i => (by cases i),
      fun _ i => (by cases i),fun _ i => (by cases i)⟩
    intro k e f i h
    cases List.mem_singleton.mp i
    cases h
    simpa [info,θ,N,z,Reread.SigMap.act] using Kept3.zv
  · exact ⟨fun _ i => (by cases i),fun _ i => (by cases i),fun _ i => (by cases i),
      fun _ _ _ h => (by cases h),fun _ i => (by cases i),fun _ i => (by cases i)⟩

theorem ok : everywhere 256 (sameBody {} "test" src N target) v c = .ok ((),c) := by cbv

theorem blocked {D : Judgement.Language} {Φ Γ e t a}
    (h : Judgement.Reads D Φ Γ e t a) (valid : Judgement.TrueAt Φ)
    (empty : Γ = []) (same : e = src) : False := by
  induction h using Judgement.Reads.rec
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) with
  | ctor head => cases head <;> cases same; contradiction
  | call head =>
    cases same
    subst_vars
    cases head with
    | localName q => cases q
    | name _ _ ne => cases ne
    | other no => exact no _ _ _ rfl
  | conv _ _ ih | compare _ _ ih => exact ih valid empty same
  | split cover _ ih =>
    obtain ⟨_,m,yes⟩ := cover valid
    exact ih _ m yes empty same
  | impossible no => exact no valid
  | _ => first | trivial | cases same

theorem notExtracts : ¬ Judgement.Extracts s marks (Rests s) := by
  intro h
  have ty : IsTy s (One θ) Plain N :=
    ⟨trivial,by rintro _ rfl; rw [show θ.act N = N by cbv]; exact Kept3.zv.ty⟩
  exact blocked (h here rfl ty plain ok (Calm.rests rfl _ _)) (fun _ i => by cases i) rfl rfl

theorem notGoal :
    ¬ ((_d : _root_.Param.Declared s) → s.holes = [] → Judgement.Extracts s marks (Rests s)) :=
  fun h => notExtracts (h Kept3.declared rfl)

theorem noSteps (I : Case → Judgement.Facts → Prop) (init : I c []) :
    ¬ Judgement.Steps (Judgement.language s marks v θ) [] src (θ.act target) (θ.act N)
      (sameBody {} "test" src N target) v I := by
  intro step
  have one : sameBody {} "test" src N target v c = .ok ((),c) := by cbv
  obtain ⟨_,h,_⟩ := step.returned init one
  exact blocked h (fun _ i => by cases i) rfl rfl

theorem noKnows {all home K} : ¬ Knows s marks all home K θ v := by
  intro h
  have := (h "refl" info named).1
  cases this

#eval show IO Unit from do
  let text := "Library M { data N { Z; S; } fn refl(): N { Z } fn test(): N { refl() } }"
  match Surface.parse "Refl8" text with
  | .ok _ => throw (IO.userError "unexpected acceptance of refl")
  | .error msg =>
    unless msg.contains "refl has a meaning of its own" do throw (IO.userError msg)
    IO.println msg

#print axioms notGoal
#print axioms noSteps
#print axioms noKnows
#print axioms ok
#print axioms notExtracts
end Right.Refl8
