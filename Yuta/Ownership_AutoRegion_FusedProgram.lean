import Yuta.Ownership_AutoRegion_InitialDerivation
import Yuta.Ownership_AutoRegion_IssuedRun

/-! Fusion for a checker with errors and two usage modes. A successful
judgment alone does not imply a successful live bill. -/
namespace AutoRegion.Joint.Closure.FusedProgram
open Yuta.Term Yuta.Admission Surface.Machine Emission.Closure IssuedRun
open AutoRegion.PremiseFold AutoRegion.PremiseFold.LocalRule
variable {D : Fams} {t : Expr}

def Safe (T : Table D) (p : Runnable D t) : Prop :=
  let r := IssuedRun.execute T.ready p
  ∃ v w peak, HoldsFor Logical.semantics D true v (({} : Scope).at_ t) ∧
    Yuta.Metatheory.Star (({} : Scope).at_ t) w ∧ Yuta.Metatheory.Compute.settled w = true ∧
    Yuta.Typing.Types D.sig [] w p.val.ty ∧
    (Worker.direct [] p.val.emit #[] (live T.ready p)).val = (r.1,peak) ∧
    r.2 = peak.shrink (limit r.1) ∧ Logical.At r.2 v r.1 ∧ ClosedHeap r.2 ∧
    Accounted #[] peak r.2

/-- All fields beyond the checked callable are propositions. -/
abbrev Program (T : Table D) (t : Expr) :=
  {p : Runnable D t // Safe T p ∧
    (∀ w : Walk D {} t, w.bill true = some p.val.cost.den) ∧
    Nonempty (Derivation D ({},t))}

@[inline] def finish (T : Table D) (q : Issued D {} t) : Program T t := by
  refine ⟨prepare q,?_,fun w => w.bill_iff.mpr ⟨⟨_,q.typed⟩,q.admit⟩,?_⟩
  · obtain ⟨v,w,peak,hv,path,normal,_,ty,_,_,eq,trim,at_,closed,account⟩ :=
      physical T (prepare q)
    exact ⟨v,w,peak,hv,path,normal,ty,eq,trim,at_,closed,account⟩
  · exact (realizable T.ready).mpr ⟨⟨Known.empty⟩,⟨_,q.typed⟩,true,_,q.admit⟩

def compile (T : Table D) (t : Expr) : E (Program T t) :=
  CheckedEmission.checkWith T.ready t (finish T)

def run (T : Table D) (t : Expr) : E Result :=
  (compile T t).map (fun p => IssuedRun.execute T.ready p.val)

theorem agrees (d : Surface.Kernel) (t : Expr) :
    run d.log.tabled.table.2 t = Closure.IssuedRun.checkRun d t := by
  unfold run compile IssuedRun.checkRun IssuedRun.check
  rw [CheckedEmission.checkWith_eq,CheckedEmission.checkWith_eq]
  cases Direct.issue d.log.tabled.table.2.ready Known.empty t <;> rfl

/-- Exact criterion for acceptance, including the concrete callable. -/
theorem complete (T : Table D) (w : Walk D {} t) (u : Uses) (f : Fn) :
    (∃ p, compile T t = .ok p ∧ p.val.val.cost.den = u ∧ p.val.val.emit = f) ↔
      w.bill true = some u ∧ Generates ops D.sig ({} : Scope) [] t f := by
  rw [CheckedEmission.generated_iff T.ready w (z := .closure) ops]
  unfold compile
  rw [CheckedEmission.checkWith_eq]
  cases Direct.issue T.ready Known.empty t with
  | error => simp [Except.map]
  | ok q =>
    simp only [Except.map,Except.ok.injEq,exists_eq_left']
    change q.cost.den = u ∧ emit q = f ↔ _
    rw [eq_comm (a := emit q) (b := f)]
    rfl


/-- A local interpretation may use split evidence, but the check answer
must be independent of that choice when premise answers are canonical. -/
abbrev Answer (D : Fams) (i : Node) :=
  Known D i.1 → WalkWith.Checked true D i.1 i.2

noncomputable def answer (T : Table D) (i : Node) : Answer D i :=
  fun n => WalkWith.project true T.ready n i.2

def Compatible (T : Table D) (a : Alg D (Answer D)) :=
  ∀ i v c, a.step i v c (Yuta.Typing.Each.build _ fun j _ => answer T j) = answer T i

private theorem constantMap {xs} (ds : Yuta.Typing.Each (Derivation D) xs) (T : Table D) :
    ds.map (fun j _ => answer T j) = Yuta.Typing.Each.build xs (fun j _ => answer T j) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [Yuta.Typing.Each.map,Yuta.Typing.Each.build,ih]

theorem eraseTree (T : Table D) (a : Alg D (Answer D)) (law : Compatible T a) :
    LocalRule.eval a = fun i _ => answer T i := by
  obtain ⟨_,_,unique⟩ := LocalRule.initial a
  refine (unique _ (LocalRule.preserves a)).trans (unique _ ?_).symm
  intro i v c ds
  rw [constantMap]
  exact (law i v c).symm

/-- Includes failures of the live demand after a successful derivation.
Only the RHS requires a derivation. -/
theorem fused (T : Table D) (a : Alg D (Answer D)) (law : Compatible T a)
    (d : Derivation D ({},t)) :
    compile T t = CheckedEmission.conclude (finish T) (LocalRule.eval a _ d Known.empty) := by
  rw [eraseTree T a law,compile,CheckedEmission.checkWith,CheckedEmission.derive_eq]
  rfl

/-- The result need not be live just because the tree exists. -/
def unused : Expr := .lam .once (.linear) (.univ 0) (.univ 0)

theorem notEnough (T : Table D) :
    Nonempty (Derivation D ({},unused)) ∧ ¬ ∃ p, compile T unused = .ok p := by
  constructor
  · apply (realizable T.ready).mpr
    refine ⟨⟨Known.empty⟩,⟨.pi .once (.linear) (.univ 0) (.univ 1),?_⟩,false,Yuta.Metatheory.tail Yuta.Metatheory.zero,?_⟩
    · simp only [unused,Scope.at_,place]
      exact .lam .univ .univ
    · exact .useLam (u := Yuta.Metatheory.zero) (v := Yuta.Metatheory.zero)
        (by intro h; contradiction) .useUniv .useUniv (by intro h; contradiction)
  · rintro ⟨p,_⟩
    have ad := p.val.val.admit
    unfold unused at ad
    generalize p.val.val.cost.den = u at ad
    cases ad with
    | useLam _ _ b fits =>
      cases b
      exact (by decide : ¬ YutaUsage.Fits (.linear) (Yuta.Metatheory.zero 0)) (fits rfl).1


/-- Proof model only. A noncanonical split can present a convertible
but syntactically different child scope. In that case specify the
answer at the requested index by the kernel. This is erased in compile. -/
noncomputable def lookup (T : Table D) : ∀ {xs}, Yuta.Typing.Each (Answer D) xs →
    ∀ j, Answer D j
  | _, .nil, j => answer T j
  | _, @Yuta.Typing.Each.cons _ _ i _ v vs, j => by
    classical
    exact if h : i = j then h ▸ v else lookup T vs j

theorem lookup_build (T : Table D) (xs : List Node) (j : Node) :
    lookup T (Yuta.Typing.Each.build xs (fun i _ => answer T i)) j = answer T j := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [Yuta.Typing.Each.build,lookup]
    split
    · subst i; rfl
    · exact ih

noncomputable def reference (T : Table D) : Alg D (Answer D) where
  step i _ _ xs n := (DerivationFold.kernel true T.ready).step n i.2
    (fun {R} m x _ => CheckedEmission.cache (lookup T xs (R,x) m))

theorem reference_law (T : Table D) : Compatible T (reference T) := by
  intro i v c
  funext n
  simp only [reference,lookup_build,CheckedEmission.cache_eq,answer]
  exact (WalkWith.project_step true T.ready n i.2).symm

theorem noTree (T : Table D) (s : Selection D) (v : Judgment D ({},t)) :
    compile T t = CheckedEmission.conclude (finish T)
      (PremiseFold.fold s T.ready (specialize s (reference T)) ({},t) v Known.empty) := by
  rw [← LocalRule.fuse]
  exact fused T _ (reference_law T) _

#print axioms noTree
#print axioms complete
#print axioms agrees
#print axioms notEnough
#print axioms finish


section Examples
private def trial (t : Expr) : Option Result := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  (run d.log.tabled.table.2 (d.entry t)).toOption

private def bit := Expr.fam "B" []
private def idB := Expr.lam .once lin bit (.var 0)
private def dup (b : YutaUsage.Grant) := Expr.lam .once b bit
  (.pack (.sigma lin lin bit bit) (.var 0) (.var 0))

#guard (trial (.var 0)).isNone
#guard (trial unused).isNone
#guard (trial (dup lin)).isNone
#guard (trial (dup (.reuse))).isSome
#guard match trial (.app idB (.intro "B" 1 [])) with
  | some (some p,h) => match h[p]? with
    | some (.node _ 1 []) => true
    | _ => false
  | _ => false
#guard match trial idB with
  | some (some 0,#[.fn [] f]) => match f.apply [some 3] with
    | .ret (some 3) => true
    | _ => false
  | _ => false
end Examples
end AutoRegion.Joint.Closure.FusedProgram
