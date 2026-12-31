import Yuta.Kernel.Noninterference
import Tests.ContextExchange
import Yuta.Surface.Observation
import Yuta.Surface.Approval

/-! Boundaries for dropping hypotheses. Successful views can be compared
at unequal depths, but an erased parameter can affect the layout of a pair.
The final example concerns descent of recursive calls. -/
namespace Research.Recovered
open Surface.Machine Yuta.Term Yuta.Admission Yuta.Observation Yuta.Metatheory

/-- The observation need not use the same depth on either side.
Both runs start in the same frame. Neither value needs to be first order
in a dead field. -/
theorem sameView {d s t s' t' l c c'} (same : SameRuntime d s t s' t')
    (left : Emits d s l t c) (right : Emits d s' l t' c')
    {g n m i j v w x y} {env : Env}
    (ev : evalAt n g c = .ok v) (ev' : evalAt m g c' = .ok w)
    (read : viewAt env i v = .ok x) (read' : viewAt env j w = .ok y) : x = y := by
  cases same.generated _ left right
  have eq := agreeUpto (fun k => (evalNext k).1 g c) n m v w ev ev'
  cases eq
  exact agreeUpto (fun k => viewNext k v) i j x y read read'

-- Ordinary calls need no hypothesis on the implementation of f.
example {d : Yuta.Typing.Sig} {s : Scope} {l f a b k mode A B c c'}
    (indirect : IsLambda f = false)
    (fn : Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k mode A B)) (dead : mode.live = false)
    (left : Emits d s l (.app f a) c) (right : Emits d s l (.app f b) c')
    {g n m i j v w x y} {env : Env}
    (ev : evalAt n g c = .ok v) (ev' : evalAt m g c' = .ok w)
    (read : viewAt env i v = .ok x) (read' : viewAt env j w = .ok y) : x = y :=
  sameView (.app indirect indirect fn fn rfl .refl (by simp [dead])) left right ev ev' read read'

-- Direct calls specialize the body. Stability of type-directed choices
-- suffices, without assuming that the two result types are equal.
example {D : Fams} {s : Scope} {mode : YutaUsage.Grant} {k A e a b l c c' on u}
    (ok : Yuta.Typing.Tidy D.sig) (dead : mode.live = false)
    (stable : Stable (Sub.put s.sub (s.at_ a)) (Sub.put s.sub (s.at_ b)) e)
    (ad : Admit D s on (.app (.lam k mode A e) a) u)
    (left : Emits D.sig s l (.app (.lam k mode A e) a) c)
    (right : Emits D.sig s l (.app (.lam k mode A e) b) c')
    {g n m i j v w x y} {env : Env}
    (ev : evalAt n g c = .ok v) (ev' : evalAt m g c' = .ok w)
    (read : viewAt env i v = .ok x) (read' : viewAt env j w = .ok y) : x = y :=
  sameView (stable.beta ok dead ad) left right ev ev' read read'

namespace Layout
open Tests.ContextExchange

private def choose := Expr.lam .once .index (.univ 0) (.pack (.var 0) (tag "B" 0) (tag "B" 1))
private def first := Expr.sigma .linear .index B B
private def second := Expr.sigma .index .linear B B
private def showPair (a : Expr) : Option View := do
  let ⟨D,h⟩ ← table
  let term := Expr.app choose a
  let ok := h.tabled.table.2.ready
  let code ← (Direct.checked ok (Known.empty (D := D)) term a)
  let v ← (evalAt 8 [] (code.output.code [])).toOption
  (viewAt (families D.sig) 8 v).toOption

-- Both specialized calls check. No type for the unspecialized body
-- follows: at an arbitrary type X there need not even be a pair.
#guard !accepts [] choose (.pi .once .index (.univ 0) (.var 0))
#guard showPair first == some (.pair [.node "B" 0 []])
#guard showPair second == some (.pair [.node "B" 1 []])
end Layout

/-- Each call can decrease a different argument and still loop. -/
theorem noIndependentDescent :
    ¬ WellFounded (fun x y : Nat × Nat => x.1 < y.1 ∨ x.2 < y.2) := by
  intro wf
  have cycle (x : Nat × Nat) (hx : x = (1,0) ∨ x = (0,1)) : False := by
    induction x using wf.induction with
    | h x ih =>
      rcases hx with rfl | rfl
      · exact ih (0,1) (.inl (by decide)) (.inr rfl)
      · exact ih (1,0) (.inr (by decide)) (.inl rfl)
  exact cycle (1,0) (.inl rfl)

#print axioms sameView
#print axioms noIndependentDescent

namespace OpenSignature
open Yuta.Typing Yuta.Metatheory

private def func : Const := ⟨"F", .index (.pi .once .index (.var 1) (.univ 0)), none⟩
private def sig : Sig := { holes := [func] }
private def ctx : Ctx := [.index (.var 0), .index (.univ 0)]
private def call := Expr.app (.global "F") (.var 0)

/-- Replacing x by the newest copy of x fails for a nonclosed global.
The domain of F stays at 1 while the type of the copied x moves to 2. -/
theorem copyFails :
    ¬ Tidy sig ∧ Types sig ctx call (.univ 0) ∧
      ¬ Has sig (.index (.var 1) :: ctx) call := by
  have fn (g : Ctx) : Types sig g (.global "F") (.pi .once .index (.var 1) (.univ 0)) :=
    .global (c := func) rfl
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have bad := h.consts "F" func rfl
    exact Bool.false_ne_true ((show fixedAt 0 func.binding.ty = false by cbv).symm.trans bad)
  · have v : Types sig ctx (.var 0) (.var 1) := by
      simpa [lift,mapVars,Binder.index] using
        (Derivation.var (conversion := true) (resolve := Selected) (d := sig)
          (g := ctx) (i := 0) (b := .index (.var 0)) rfl)
    simpa [Yuta.Term.subst,mapVars,call] using
      (Derivation.app (conversion := true) (fn ctx) (.refl _)
        (.cons (x := .var 0) (by simpa using v) .nil))
  · rintro ⟨_,j⟩
    obtain ⟨_,_,_,_,f,x,_⟩ := TypesWith.ofApp j
    have v : Types sig (.index (.var 1) :: ctx) (.var 0) (.var 2) := by
      simpa [lift,mapVars,Binder.index] using
        (Derivation.var (conversion := true) (resolve := Selected) (d := sig)
          (g := .index (.var 1) :: ctx) (i := 0) (b := .index (.var 1)) rfl)
    have clash := (typeUnique (fn _) f).pi.2.2.1.trans (typeUnique x v)
    have eq := clash.unique (by simp [normal]) (by simp [normal])
    cases eq
end OpenSignature

namespace ShortArm
open Yuta.Metatheory
private def identity := Expr.lam .once .index (.univ 0) (.var 0)
private def branch := Expr.lam .once .index (.univ 0) identity
private def fold (xs : List Expr) :=
  Expr.elim "K" [[false]] (.univ 0) [branch] (.intro "K" 0 xs)

-- Current iota checks arity. A rule discarding the scrutinee on raw
-- terms still cannot equate the short call to the constant result.
theorem boundary :
    step (fold [.univ 0]) = some (.app branch (.univ 0)) ∧
    step (fold []) = none ∧ ¬ Join (fold []) identity := by
  refine ⟨rfl,rfl,fun h => ?_⟩
  have eq := h.unique (by simp [normal,fold,branch,identity]; rfl)
    (by simp [normal,identity])
  contradiction
end ShortArm
#print axioms OpenSignature.copyFails
#print axioms ShortArm.boundary

namespace Source
open Surface
private def course := "Spec M {
  data N { Z; S(N); }
  fn f(a:N):N {
    match a { Z=>Z; S(k)=>{ let x:N=match k { Z=>Z; S(j)=>f(j); }; Z }; }
  }
  fn g(a:N):N {
    match a { Z=>Z; S(k)=>{ let x:N=match k { Z=>Z; S(j)=>S(g(j)); }; Z }; }
  }
  law l(a:N):f(a)==g(a) { refl }
}"
private def cycle := "Spec M {
  data N { Z; S(N); }
  fn f(a:N, b:N):N {
    match a { S(j)=>f(j,S(b)); Z=>match b { Z=>Z; S(k)=>f(S(Z),k); }; }
  }
}"
private def force := "Spec M {
  data N { Z; S; }
  data E {}
  fn force(f: N -> E): E { f(Z) }
  fn bad: N { rewrite match force(fn(x) { match x { Z => Z; S => Z; } }) {}; S }
}"

-- Preserve the equation of the two open recursive calls, beyond
-- agreement on a sample of closed inputs. Require successful parsing
-- before treating either negative test as a checker rejection.
#guard (parse "course" course >>= accept).isOk
#guard [cycle, force].all fun text =>
  match parse "example" text with
  | .ok specs => !(accept specs).isOk
  | .error _ => false
end Source
end Research.Recovered
