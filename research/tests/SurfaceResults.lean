import research.RequirementComposition
import Yuta.Kernel.TypeUniqueness
import Yuta.Surface.AfterNames
import Tests.SourceProof.Branches
import Tests.SourceProof.Witness
import Yuta.Surface.Search
import research.ParameterizedRenaming

namespace Surface.Results
open Yuta.Term Yuta.Metatheory Yuta.Decision.Requirements Yuta.Information

theorem infer_check {d : _root_.Yuta.Typing.Sig} {g : Ctx} {t a b : Expr} (h : _root_.Yuta.Typing.Types d g t a) :
    _root_.Yuta.Typing.Types d g t b ↔ Join a b := ⟨_root_.Yuta.Typing.typeUnique h, h.conv⟩

/-- What is left to ask once a type `a` of the term is known: that the wanted
type agrees with it, what the term may use, and the budget. -/
theorem infer_request (D : Yuta.Admission.Fams) (S : Yuta.Admission.Scope) (t a b : Expr) (u : Yuta.Term.Uses)
    (h : _root_.Yuta.Typing.Types D.sig S.ctx (S.at_ t) (S.at_ a)) :
    Yuta.Admission.TermOK D S t b u ↔
      Join (S.at_ a) (S.at_ b) ∧ Yuta.Admission.Admit D S true t u ∧ _root_.Yuta.Typing.Budget S.frame u :=
  ⟨fun k => ⟨(infer_check h).mp k.typed,k.admit,k.budget⟩,fun ⟨j,m,k⟩ => ⟨(infer_check h).mpr j,m,k⟩⟩

def approvedWorld (prepare : Builder) (src : List Surface.Spec) : Option World :=
  (certify prepare src).toOption.map fun r => (release r).world

theorem completion {X : Type} (propose : X → Option (List Surface.Spec)) (prepare : Builder)
    (post : World → Prop) (x : X) :
    Yuta.Decision.Requirements.Needs (chain (graph propose) (graph (approvedWorld prepare))) post x ↔
      ∃ src b, propose x = some src ∧ Approved prepare src b ∧ post b.core := by
  rw [chain_iff,graph_iff]
  cases propose x with
  | none => simp [Yuta.Decision.Requirements.Good]
  | some src =>
    simp only [Yuta.Decision.Requirements.Good,graph_iff,Option.some.injEq]
    constructor
    · unfold approvedWorld
      cases e : certify prepare src with
      | error => exact fun h => False.elim h
      | ok r => exact fun h => ⟨src,r.val,rfl,r.property,h⟩
    · rintro ⟨_,b,rfl,h,ok⟩
      obtain ⟨r,e,rfl⟩ := (certify_iff ..).mpr h
      unfold approvedWorld
      rw [e]
      exact ok

def executions (w : World) := fun key inputs => w.run key inputs

theorem world_sufficient (prepare : Builder) :
    Keeps (fun r : Σ src, {b // Approved prepare src b} => (release r.2).world)
      (fun r => executions r.2.val) :=
  fun x y h => by
    funext key inputs
    exact (x.2.val.run_core key inputs).symm.trans
      ((congrArg (fun w : World => w.run key inputs) h).trans (y.2.val.run_core key inputs))

open Meaning
namespace Example
def z : Ctor := {pos := {}, name := "Z", fields := [], result := none}
def natD : DataDecl := {pos := {}, name := "N", info := true, ctors := some [z]}
def f : FnDecl := {pos := {}, name := "f", law := false, out := some (.name {} "N" []), body := some (.name {} "Z" [])}
def home : Surface.Spec := {pos := {}, name := "A", items := [.data natD,.fn f]}
def table : Inst := {ref := .mk "A.N" [], owner := "A", family := "A.N", info := true, ctors := [("Z",0)]}
def term : Expr := .intro "A.N" 0 []

-- The constructor spelling and tag alone used to admit this foreign type.
theorem reject_foreign (e : Surface.Env) :
    ¬ (Translation.target {env := e, insts := [table]}).builds term "B" "N" "Z" [] := by
  rintro ⟨_,_,_,⟨⟨i,hi,key,_⟩,_⟩,_⟩
  simp only [List.mem_singleton] at hi
  subst i
  exact (by decide : ("A.N" : String) ≠ "B.N") key

/-- A world with the constructor table of the example: `N` is the closed family
`k`, which has no parameters. -/
structure Holds (w : World) (k : String) : Prop where
  inst : table ∈ w.insts
  name : (((w.env.kernel.needs.get? "A.N").map (·.name)).getD "A.N") = k
  found : ∃ f, w.env.kernel.fams.sig.find k = some f ∧ f.params = 0

theorem bareHere {x : String} (h : "A.".toList.isPrefixOf x.toList = false) : bare "A" x = x := by
  unfold bare
  rw [show ("A" : String) ++ "." = "A." by decide,h,Bool.and_false]
  rfl

theorem typeHere : named [home] "A" "N" dataItem = some ("A",natD) := by
  unfold named
  rw [bareHere (by decide)]
  rfl

theorem bodyHere : Meaning.body [home] "A" "f" = some ("A",f) := by
  unfold Meaning.body named
  rw [bareHere (by decide)]
  rfl

theorem supported {w k} (h : Holds w k) : Supported [home] [home] 2 w home f [] (.intro k 0 []) := by
  refine ⟨.con "Z" [],⟨2,?_⟩,?_⟩
  · simp only [evalAt,show home.name = "A" from rfl,show f.name = "f" from rfl,bodyHere]
    rfl
  · have e : Meaning.stated [home] 2 home f [] = .data "A" "N" [] [] := by
      change typeAt [home] 2 {home := "A", types := []} (.name {} "N" []) = _
      rw [typeAt]
      simp only [typeHere]
      rfl
    rw [e]
    exact .leaf (md := home) (d := natD) (c := z) (.head _) rfl rfl rfl rfl rfl rfl rfl
      ⟨k,0,[],⟨⟨table,h.inst,rfl,h.name,.head _⟩,h.found⟩,⟨_,.refl,.refl⟩⟩

theorem preserved {w k} (h : Holds w k) : (Translation.target w).Faithful [home] [] 2
    (fun m d args t => m = home ∧ d = f ∧ args = [] ∧ t = .intro k 0 []) := by
  apply faithful_of_supported
  rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
  exact supported h

/-- Check that the operational compiler actually selects the term and
constructor table used in the mathematical example, and that `Holds` is true of it. -/
private def agrees : Err Bool := do
  let r ← certify build [home]
  let w := (release r).world
  let some e := w.env.globals.find? (·.name == "A.f") | throw "missing f"
  let .definition t := e.source | throw "no body"
  let some i := w.insts.find? (·.ref == table.ref) | throw "no N"
  let k := ((w.env.kernel.needs.get? "A.N").map (·.name)).getD "A.N"
  return t == term && i.family == table.family && i.ctors == table.ctors &&
    w.env.kernel.module.scope.at_ (w.env.kernel.entry (.global "A.f")) == .intro k 0 [] &&
    ((w.env.kernel.fams.sig.find k).any (·.params == 0)) &&
    (w.run "A.f" []).toOption == some "Z"

#guard agrees.toOption == some true

-- Substitution is ordered when a filling introduces another unknown.
private def pending := [{home with items := [.data natD,.fn {f with body := some (.hole {} "x")}]}]
private def deferX := plug "x" (.hole {} "y")
private def solveY := plug "y" (.name {} "Z" [])
#guard (certify build (solveY (deferX pending))).isOk
#guard !(certify build (deferX (solveY pending))).isOk
#guard (build (deferX pending)).toOption.any fun b => b.holes.length == 1

private def renamed : Err Bool := do
  let src := fun x (y : String) => parse "alpha" ("Spec A { data N { Z; } fn f(" ++ x ++ ": N, " ++ y ++ ": N): N { " ++ x ++ " } }")
  let a ← src "x" "y"
  let b ← src "y" "x"
  let c ← parse "alpha" "Spec A { data N { Z; } fn f(x: N, y: N): N { y } }"
  -- The name of a parameter is no part of what a declaration says; its place is.
  return (common a a false).contains "A.f" && (common a b false).contains "A.f" && !(common a c false).contains "A.f"

#guard renamed.toOption == some true
-- Proposals from inconsistent observations are first-wins. The checker
-- must still validate every argument under the proposed assignment.
private def proposed (a b : String) :=
  let other := {table with family := "A.M", ref := .mk "A.M" []}
  let w : World := {insts := [table,other]}
  let add := fun k => learn w ["T"] (.name {} "T" []) (.fam k [])
  (add b (add a [])).lookup "T"
#guard proposed "A.N" "A.M" == some (.mk "A.N" [])
#guard proposed "A.M" "A.N" == some (.mk "A.M" [])
end Example

theorem position_minimal {M : Type} (send : Option Nat → M) :
    Keeps send (fun i (vs : List Nat) => Surface.Names.readAt vs i) ↔
      Function.Injective send := by
  constructor
  · intro h i j e
    exact (Surface.Names.position_exact i j).mp (congrFun (h i j e))
  · intro h i j e
    rw [h e]

/-- What an accepted call returns is the one normal form of its term, whichever
way that was computed. -/
theorem answer_agrees (d : Kernel) (whole : Yuta.Admission.Whole d.module.items) {t ty r out : Expr} {n : Nat}
    (ok : d.accepts t ty = true) (h : d.answer t = .ok r) (old : computeAt n (d.module.scope.at_ (d.entry t)) = .ok out) :
    r = out := by
  obtain ⟨p,s,_⟩ := d.answer_safe whole ok h
  obtain ⟨q,s'⟩ := Yuta.Metatheory.Compute.correct old
  exact Compute.starSettled (Machine.meets p q s') s

/-- Moving a bound occurrence cannot change its value if its binding is
preserved. Both sides must resolve locally to exclude global fallbacks. -/
theorem local_value (all : List Surface.Spec) (n : Nat) (m : String) (p q : Pos) (x y : String)
    (a b : Bindings) (v : Meaning.Val) (ha : a.lookup x = some v)
    (pos : Surface.Names.position x (a.map Prod.fst) = Surface.Names.position y (b.map Prod.fst))
    (env : a.map Prod.snd = b.map Prod.snd) :
    evalAt all n m a (.name p x []) = evalAt all n m b (.name q y []) := by
  have hb := (Surface.Names.rename_local x y a b pos env).symm.trans ha
  cases n with
  | zero => rfl
  | succ n => simp only [evalAt,local_,List.isEmpty_nil,ite_true,ha,hb]

#print axioms completion
#print axioms Example.preserved
#print axioms answer_agrees
#print axioms Kernel.answer_safe
#print axioms Surface.Names.Tracks.same
end Surface.Results

namespace Surface.Results
open Yuta.Term
#guard !agreeOnIndex (.error "x") (.error "x")
#guard !agreeOnIndex (.error "x") (.ok (.univ 0))
#guard agreeOnIndex (.ok (.univ 0)) (.ok (.univ 0))
#guard !Yuta.Observation.View.same (.pair [.node "A" 0 []]) (.pair [.node "B" 0 []])
#guard !Yuta.Observation.View.same (.node "A" 0 []) (.node "A" 1 [])
#guard !Yuta.Observation.View.same (.pair []) (.pair [.pair []])

#print axioms Kernel.observe_iff
#print axioms Requirements.order_independent
#print axioms Meaning.leaf_to_machine
end Surface.Results
