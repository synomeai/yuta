import Yuta.Kernel.FundamentalLemma
import Yuta.Kernel.Spine

-- The environment audit supplies every premise about declared families.
namespace Yuta.Metatheory
open Yuta.Term Expr

-- Every type in the context is itself typed over the older entries.
inductive Formed (d : Env) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Judges d g b.ty (.univ l) → Formed d (b::g)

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

def IndexTyped (d : Env) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => Judges d g a (.univ 0) ∧ IndexTyped d (.index a::g) as

def RowTyped (d : Env) (key : String) (f : Family) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => Inst d g [] (f.indices.map Binder.index) result
  | g,.stored b::fs => Judges d g b.ty (.univ 0) ∧ RowTyped d key f result (b::g) fs
  | g,.child m ix::fs => Inst d g [] (f.indices.map Binder.index) ix ∧
      RowTyped d key f result (⟨m,.fam key ix⟩::g) fs

-- Each family is typed over the older ones and has a fresh name.
def Registered : List (String × Bool × Family) → Prop
  | [] => True
  | (key,_,f)::fs => Registered fs ∧ fs.lookup key = none ∧
      ∃ d : Env, d.families = fs ∧ d.globals = [] ∧ IndexTyped d [] f.indices ∧
        ∀ row ∈ f.rows, RowTyped d key f row.result [] row.fields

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

theorem plugSnoc (seen : List Expr) (x : Expr) : Yuta.Metatheory.Sub.put (plug seen) x = plug (x::seen) := by
  funext i; cases i <;> simp [Yuta.Metatheory.Sub.put,plug]

section
variable {d : Env} {M N : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d) (same : M.known = N.known) (ext : Extends M N)
include good sig noGlobals ad scopes same ext

omit good sig noGlobals ad scopes same in
theorem smallMeans {A P} (h : Small N A P) : Means M A P :=
  h.mono (fun _ e => e.elim) fun k n => ⟨trivial,(ext k n).2⟩

end

-- Reading the declarations back from the audit.
theorem indexLoop {d : Env} {fn : Expr → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → Judges d g a (.univ 0) ∧ r = .yield (.index a::g))
    {as g out} (ok : forIn as g fn = .ok out) : IndexTyped d g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step a g r x
    exact ⟨p,ih tail⟩

theorem fieldLoop {d : Env} {key f result} {fn : Field → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → (match a with
      | .stored b => Judges d g b.ty (.univ 0)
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

theorem rowLoop {α β : Type} {xs : List α} {init out : β} {fn : α → β → E (ForInStep β)}
    (ok : forIn xs init fn = .ok out) (P : α → Prop)
    (step : ∀ a b r, fn a b = .ok r → P a ∧ ∃ y, r = .yield y) : ∀ x ∈ xs, P x := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,_,rfl⟩ := step a init r x
    exact List.forall_mem_cons.mpr ⟨p,ih tail⟩

def declareOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

end Yuta.Metatheory
