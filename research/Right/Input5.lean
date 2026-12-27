import research.Right.Checked5

/-! A derivation in a global environment that the interpretation does not
    realize. A module input is not an external entry. -/
namespace Right.Input5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Right.Kept3 Right.Argument4
open Right.Waiting3.Example (N z nm ps)

def input : Entry := ⟨"u",⟨reuse,void⟩,.moduleInput⟩
def base := {before with env := {before.env with globals := input :: before.env.globals}}
def context := {view with vars := []}
def begun := base.more void
def stored := begun.register context {} ps bodyE outerType
def bad := Expr.app (.global (waitName 0)) (.global "u")

theorem plain : Plain "u" := by
  refine ⟨?_,?_,?_⟩ <;> intro n h <;>
    have := congrArg String.toList h <;> simp [freshName,partName,waitName] at this

theorem start : Made live context base := by
  have m : Made live context before := made.view rfl rfl (fun _ i => by cases i)
  refine ⟨m.known,m.plain,m.fresh,m.parts,?_,m.facts,?_,m.vars,
    ⟨m.reserved.live,?_,fun _ i => by cases i⟩,m.scope⟩
  · intro x i
    cases i with
    | head => exact ⟨fun n e => (plain.1 n e).elim,fun n e => (plain.2.1 n e).elim⟩
    | tail _ i => exact m.below x i
  · intro x i src
    cases i with
    | head => cases src
    | tail _ i => exact m.typed x i src
  · intro x i n e
    cases i with
    | head => exact (plain.2.2 n e).elim
    | tail _ i => exact m.reserved.entries x i n e

theorem valid : Good live θ s context base := by
  have g : Good live θ s context before := good.view rfl rfl (fun _ i => by cases i)
  refine ⟨g.right,g.facts,?_,g.vars,g.captured⟩
  intro x i src
  cases i with
  | head => cases src
  | tail _ i => exact g.typed x i src

theorem state : CheckedState names context stored := by
  refine ⟨((start.back (laterMore base void) rfl).register (a := outerType)
    (p := {}) (ps := ps) (b := bodyE) ⟨trivial,trivial⟩).2,?_,
    fun _ i => (by cases i),?_,fun _ i => by cases i⟩
  · intro e he g hg eq
    simp only [stored,Case.register,begun,Case.more,base,before,List.mem_cons,List.not_mem_nil,or_false] at he hg
    rcases he with rfl|rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  · intro w i x h
    cases List.mem_singleton.mp i
    cases h

theorem deriv : Judges stored.env [] bad N := by
  have fn : Judges stored.env [] (.global (waitName 0)) outerType :=
    registeredType (f := ⟨waitName 0,context,begun.toFrame,{},ps,bodyE,outerType⟩) state.toMade (.head _)
  have arg : Judges stored.env [] (.global "u") void :=
    .global (e := input) (i := 2) (by exact .tail _ (.tail _ (.head _))) rfl
  have t := Judges.app fn (x := .global "u") .refl (.cons (by rw [runEmpty]; exact arg) .nil)
  simpa [bad,N,UK2.subst,mapVars] using t

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem registered : Reread.lambda 64 {} ps bodyE outerType context base =
    .ok ((.global (waitName 0),outerType),stored) := by cbv

theorem stops : bindPat 66 (.ctor {} "Z" []) bad N context stored =
    .error (.never stored.waiting) := by cbv

theorem notEnough : ∃ η, Good names η s context stored ∧
    Checked s (Now s (· = η) names context stored) names stored bad N ∧
    ¬ Is s (Now s (· = η) names context stored) names (.global "u") void ∧
    ∀ A B, ¬ Says s (· = η) names context stored (bindPat 66 (.ctor {} "Z" []) bad N) A B := by
  have k : UK3.In live 0 outerType := ⟨trivial,trivial⟩
  have te : Ty s.fams void := Ty.fam declared rfl (f := empty) rfl trivial
  have ty : Ty s.fams outerType := .pi te fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty
  have j : El s.fams f outerType := El.lam ty fun u sh i => (noArg u sh i).elim
  have j' : El s.fams f (θ.act outerType) := by simpa [outerType,void,N,Reread.SigMap.act,θ] using j
  have sh : Shut f := fun σ => by simp [f,void,z]
  have m := start.back (laterMore base void) rfl
  obtain ⟨η,e,g,h,_⟩ := (valid.back start (laterMore base void) rfl).register
    (p := {}) (ps := ps) (b := bodyE) m k sh j'
  change η.glob (waitName 0) = f at h
  refine ⟨η,g,⟨⟨⟨.inr rfl,.inl (.inl plain)⟩,trivial,?_⟩,deriv⟩,?_,
    fun _ _ p => p.never _ stops η g rfl⟩
  · rintro ξ ⟨eq,_⟩
    subst ξ
    have ev : Ev (.app f (η.glob "u")) z := by
      refine Ev.beta.trans ?_
      simp [z,UK2.subst,mapVars]
      exact .refl _
    simpa [bad,N,z,Reread.SigMap.act,e.fam,θ,h] using zv.even ev.symm
  · intro j
    have u := j.mean η ⟨rfl,g⟩
    rw [show η.act void = void by simp [void,Reread.SigMap.act,e.fam,θ]] at u
    exact noArg _ (g.shut j.live) u

#print axioms state
#print axioms registered
#print axioms deriv
#print axioms stops
#print axioms notEnough
end Right.Input5
