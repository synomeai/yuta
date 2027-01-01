import Yuta.Kernel_FundamentalLemma
import Yuta.Kernel_Spine

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

-- The environment audit supplies every premise about declared families.
namespace Yuta.Metatheory
open Yuta.Term Expr

abbrev Formed (d : Env) := Yuta.Typing.FormedFor (TypesWith Listed (asSig d))

theorem formLoop {P : Ctx → Prop} {fn : Binder → Ctx → E (ForInStep Ctx)}
    (step : ∀ b g r, fn b g = .ok r → P g → P (b::g) ∧ r = .yield (b::g))
    {bs g out : Ctx} (old : P g) (ok : forIn bs g fn = .ok out) :
    out = bs.reverse ++ g ∧ P out := by
  induction bs generalizing g with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst out; exact ⟨rfl,old⟩
  | cons b bs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step b g r x old
    obtain ⟨e,all⟩ := ih p tail
    exact ⟨by simpa using e,all⟩

abbrev IndexTyped (d : Env) := Yuta.Typing.IndexTypesFor (TypesWith Listed (asSig d))

abbrev RowTyped (d : Env) (key : String) (f : Family) :=
  Yuta.Typing.RowTypesWith Yuta.Typing.Listed (Yuta.Typing.Ordered.asSig d) key f.indices

-- Registration sees only the signature of the earlier families.
open Yuta.Typing (IndexTypesFor TypesWith Listed RowTypesWith) in
def Registered : Yuta.Typing.Ordered.Entries → Prop
  | [] => True
  | (key,_,f)::fs =>
    let D := Yuta.Typing.Ordered.signature fs
    Registered fs ∧ fs.lookup key = none ∧ IndexTypesFor (TypesWith Listed D) [] f.indices ∧
      ∀ r ∈ f.rows, RowTypesWith Listed D key f.indices r.result [] r.fields

def Extends (M : Model) (N : Model) := ∀ k, N.known k →
  M.known k ∧ N.data k = M.data k ∧ N.index k = M.index k

theorem knownLookup {fs : List (String × Bool × Family)} {k} (h : (model fs).known k) :
    fs.lookup k ≠ none := by
  induction fs with
  | nil => exact h.elim
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    rw [List.lookup_cons]
    rcases h with rfl | h
    · simp
    · split
      · simp
      · exact ih h

/-- The universe used for indices may be smaller than the one interpreting the context. -/
theorem Logical.Unary.telescope {I S : ReadingOf Expr} {J : Ctx → Expr → Expr → Prop} {g bs seen}
    (t : Yuta.Typing.SmallTele J g bs) (v : Logical.Unary I (plug seen) g)
    (read : ∀ {g a seen}, J g a (.univ 0) → Logical.Unary I (plug seen) g → ∃ Q, S (Yuta.Term.subst seen a) Q)
    (lift : ∀ {A P}, S A P → I A P) : TelOK S seen bs := by
  induction bs generalizing g seen with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨read t.1 v,fun Q x q hx => ih t.2 ?_⟩
    rw [← plugSnoc]
    exact v.snoc (by rw [runPlug]; exact lift q) hx

/-- Variables inhabit their types at every shift of a formed context. -/
theorem Logical.Unary.formed {I : ReadingOf Expr} {J : Ctx → Expr → Expr → Prop} {g}
    (w : Yuta.Typing.FormedFor J g)
    (read : ∀ {g a l s}, J g a (.univ l) → Logical.Unary I s g → ∃ P, I (run s a) P ∧ Candidate P) :
    ∀ k, Logical.Unary I (fun i => .var (i+k)) g := by
  induction w with
  | nil => intro _ _ _ e; simp at e
  | cons _ j ih =>
    intro k
    have v := ih (k+1)
    obtain ⟨_,p,c⟩ := read j v
    exact v.snocVar p c

theorem smallMeans {M N : Model} (ext : Extends M N) {A P} (h : Small N A P) : Means M A P :=
  h.mono (fun _ e => e.elim) fun k n => ⟨trivial,(ext k n).2⟩

-- Reading the declarations back from the audit.
/-- Read each index in the context produced by its predecessors. The
invariant may be trivial or carry formation evidence for the next step. -/
theorem indexLoop {P : Ctx → Expr → Prop} {I : Ctx → Prop} {fn : Expr → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → I g → P g a ∧ I (.index a::g) ∧ r = .yield (.index a::g))
    {as : List Expr} {g out} (w : I g) (ok : forIn as g fn = .ok out) :
    Yuta.Typing.TeleFor P g (as.map Binder.index) := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,next,rfl⟩ := step a g r x w
    exact ⟨p,ih next tail⟩

theorem fieldLoop {d : Env} {key f result} {fn : Field → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → (match a with
      | .stored b => TypesWith Listed (asSig d) g b.ty (.univ 0)
      | .child _ ix => Inst d g [] (Family.indices f |>.map Binder.index) ix) ∧
        r = .yield (a.binding key::g))
    {fs g out} (ok : forIn fs g fn = .ok out)
    (last : Inst d out [] (f.indices.map Binder.index) result) : RowTyped d key f result g fs := by
  induction fs generalizing g with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst ok; exact last
  | cons a as ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step a g r x
    cases a with
    | stored b => exact ⟨p,ih tail⟩
    | child m ix => exact ⟨p,ih tail⟩

def declareOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

end Yuta.Metatheory
