import research.FamilyRules
import research.AutoRegion.SourceRule
import research.History
import research.DerivationMinimum
import Yuta.Kernel.Minimality
import Tests.NativeRun
import Yuta.Kernel.Copied

/-! Source-level elimination and minimality. Run with
    lake env lean research/FamilyElimination.lean

The row theorem is relative to a fixed recursion mask and a closed domain.
The generator handles linear, unindexed recursive fields and stored bits.
The unbounded operation proofs concern unary naturals. The final checks
exercise additional shapes through the surface compiler and evaluator. -/
namespace FamilyElimination
open YutaUsage.Grant (linear)
open Yuta.Term Yuta.Metatheory AutoRegion.SourceRule
namespace Study
open Yuta.Minimality
variable (k : String) (f : Family) (route : Row → List Bool) (m : Expr)
abbrev routes := f.rows.map route
def runFold (arm : Nat → Row → Expr) (x : Expr) :=
  Expr.elim k (routes f route) m (f.rows.zipIdx.map fun (r,j) => arm j r) x
variable (valid : Expr → Prop) (spec : Expr → Expr)
def Good (arm : Nat → Row → Expr) :=
  ∀ x, Tree k (routes f route) x → valid x → Join (runFold k f route m arm x) (spec x)
def Local (j : Nat) (a : Row → Expr) :=
  ∀ r xs, f.rows[j]? = some r → Tree k (routes f route) (.intro k j xs) →
    valid (.intro k j xs) →
    Join (apps (a r) (arguments spec (xs.zip (route r)))) (spec (.intro k j xs))
def Closed :=
  ∀ j xs r, f.rows[j]? = some r → valid (.intro k j xs) →
    ∀ x, (x,true) ∈ xs.zip (route r) → valid x

theorem rowIff (arm : Nat → Row → Expr) (cl : Closed k f route valid) :
    Good k f route m valid spec arm ↔ ∀ j, Local k f route valid spec j (arm j) := by
  have one (j : Nat) (xs : List Expr) (r : Row) (hr : f.rows[j]? = some r)
      (hw : (route r).length = xs.length)
      (h : ∀ x, (x,true) ∈ xs.zip (route r) →
        Join (runFold k f route m arm x) (spec x)) :
      Join (runFold k f route m arm (.intro k j xs))
        (apps (arm j r) (arguments spec (xs.zip (route r)))) := by
    have slot : (f.rows.zipIdx.map fun (r,i) => arm i r)[j]? = some (arm j r) := by
      simp [hr]
    have path : (routes f route)[j]? = some (route r) := by simp [routes,hr]
    exact (headPar (dispatch (id := k) (m := m) slot path hw)).join.trans
      (applications h (.refl _))
  constructor
  · intro h j r xs hr tr v
    have goal := h _ tr v
    cases tr with
    | node sel w sub =>
      simp [routes,hr] at sel
      subst_vars
      exact (one j xs r hr w (fun x e => h _ (sub x e) (cl j xs r hr v x e))).symm.trans goal
  · intro h x tr
    induction tr with
    | @node j xs bits sel w sub ih =>
      intro v
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [routes,List.getElem?_map] using sel : f.rows[j]?.map route = some bits)
      exact (one j xs r hr w (fun x e => ih x e (cl j xs r hr v x e))).trans
        (h j r xs hr (.node sel w sub) v)

#print axioms rowIff

/- A correction may substitute a verified result at each selected position.
The comparison is over the same positions and the same operation. -/
open Classical in
noncomputable def select {I V : Type} (base good : I → V) (keep : I → Prop) :=
  fun i => if keep i then good i else base i

theorem leastFix {I V : Type} (correct : (I → V) → Prop) (test : I → V → Prop)
    (law : ∀ p, correct p ↔ ∀ i, test i (p i)) (base good : I → V) (ok : correct good) :
    let succeeds := fun mask => correct (select base good mask)
    let need := fun i => ¬ test i (base i)
    Least succeeds id need ∧ ∀ i, required succeeds id i ↔ need i := by
  intro succeeds need
  apply realize _ _ _ _ _ (fun _ => Iff.rfl)
  intro mask
  rw [show succeeds mask ↔ _ from law _]
  constructor
  · intro h i bad
    by_cases sel : mask i
    · exact sel
    · exact (bad (by simpa [select,sel] using h i)).elim
  · intro h i
    by_cases sel : mask i
    · simpa [select,sel] using (law _).mp ok i
    · simp only [select,ite_eq_right sel]
      exact Classical.byContradiction (fun bad => sel (h i bad))

theorem leastRows (cl : Closed k f route valid) (base alt : Nat → Row → Expr)
    (good : Good k f route m valid spec alt) :
    let ok := fun p => Good k f route m valid spec (select base alt p)
    let need := fun j => ¬ Local k f route valid spec j (base j)
    Least ok id need ∧ ∀ j, required ok id j ↔ need j := by
  exact leastFix (Good k f route m valid spec) (Local k f route valid spec) (fun a => rowIff k f route m valid spec a cl) base alt good

#print axioms leastRows

open Yuta.Admission

theorem jointMinimum (cl : Closed k f route valid) (base alt : Nat → Row → Expr)
    (good : Good k f route m valid spec alt) {D : Fams} {S : Scope} (x : Expr)
    (ok : Yuta.Typing.Ready D.sig) (ctx : Known D S)
    (q : Issued D S (runFold k f route m alt x)) :
    Least (fun p : (Nat → Prop) × Rights S =>
        Good k f route m valid spec (select base alt p.1) ∧
        supports D S true (runFold k f route m alt x) p.2)
      (fun p => Sum.elim p.1 (holdsRight (S := S) p.2))
      ((fun j => ¬ Local k f route valid spec j (base j)),rights S q.cost.den) :=
  product _ _ (leastRows k f route m valid spec cl base alt good).1
    (Yuta.Minimality.issued ok ctx q)

#print axioms jointMinimum

/-! A branch is typed after placement, but charged before placement.
The bill at position j records both recursive modes and usage. -/
open Yuta.Typing
abbrev Bill := List YutaUsage.Grant × Uses
variable (D : Fams) (S : Scope) (n : Nat) (Ps ps : List Expr)

def One (r : Row) (j : Nat) (a : Expr) (v : Bill) :=
  Yuta.Typing.Arms D.sig S.ctx n Ps k ps (S.at_ m) [((r,j), route r, S.at_ a)] ∧
  Branches D S true n k [((r,j), route r, a)] [v]

theorem pieces (a : Nat → Row → Expr) (rs : List (Row × Nat)) (vs : Bills) :
    let bits := rs.map fun t => route t.1
    let bs := rs.map fun (r,j) => a j r
    (Yuta.Typing.Arms D.sig S.ctx n Ps k ps (S.at_ m) (rs.zip (bits.zip (bs.map S.at_))) ∧
     Branches D S true n k (rs.zip (bits.zip bs)) vs) ↔
    vs.length = rs.length ∧ ∀ (i : Nat) r j, rs[i]? = some (r,j) →
      ∃ v, vs[i]? = some v ∧ One k route m D S n Ps ps r j (a j r) v := by
  induction rs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨fun _ => ⟨rfl, by simp⟩,fun _ => ⟨.empty,.useEmpty⟩⟩
    | cons => exact ⟨fun ⟨_,h⟩ => (by cases h),fun ⟨e,_⟩ => by cases e⟩
  | cons t rs ih =>
    obtain ⟨r,j⟩ := t
    cases vs with
    | nil => exact ⟨fun ⟨_,h⟩ => (by cases h),fun ⟨e,_⟩ => by cases e⟩
    | cons v vs =>
      simp only [List.map_cons,List.zip_cons_cons,List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨t,u⟩
        cases t with | branch s idle ty ts =>
          cases u with | useBranch b use us =>
            obtain ⟨len,tail⟩ := (ih _).mp ⟨ts,us⟩
            refine ⟨len,?_⟩
            intro i r' j' h
            cases i with
            | zero =>
              simp at h
              obtain ⟨rfl,rfl⟩ := h
              exact ⟨_,rfl,.branch s idle ty .empty,.useBranch b use .useEmpty⟩
            | succ i => exact tail i r' j' h
      · rintro ⟨len,all⟩
        obtain ⟨v',h,t,u⟩ := all 0 r j rfl
        have eq : v = v' := Option.some.inj h
        subst v'
        obtain ⟨ts,us⟩ := (ih vs).mpr ⟨len,fun i => all (i+1)⟩
        cases t with | branch s idle ty _ =>
          cases u with | useBranch b use _ =>
            exact ⟨.branch s idle ty ts,.useBranch b use us⟩

variable (d : Yuta.Typing.Decl) (x A : Expr) (u : Uses)

/-- All premises shared by the arms of one elimination, including the
conversion to the requested result and the budget for the combined usage. -/
def Header (ix : List Expr) (vs : Bills) :=
  Yuta.Typing.Types D.sig S.ctx (S.at_ x) (.fam k ix) ∧
  (ix.take d.params).length = d.params ∧ Idle d.params (S.at_ m) ∧
  (∃ l, Yuta.Typing.Types D.sig S.ctx (S.at_ m)
    (d.motive k (ix.take d.params) l)) ∧
  Join (apps (S.at_ m) (ix ++ [S.at_ x])) (S.at_ A) ∧
  (∃ w, Admit D S false m w) ∧
  (∃ v, Admit D S true x v ∧ Demand.logical.elim v vs = u) ∧
  Budget S.frame u ∧ vs.length = d.shape.rows.length

def Slot (ix : List Expr) (vs : Bills) (j : Nat) (b : Row → Expr) :=
  ∀ r, d.shape.rows[j]? = some r → ∃ v, vs[j]? = some v ∧
    One k route m D S d.params (d.shape.indices.take d.params) (ix.take d.params) r j (b r) v

/-- Split a checked elimination exactly, preserving the total usage u. -/
theorem termRows (found : D.sig.find k = some d) (a : Nat → Row → Expr) :
    TermOK D S (runFold k d.shape route m a x) A u ↔
    ∃ ix vs, Header k m D S d x A u ix vs ∧ ∀ j, Slot k route m D S d ix vs j (a j) := by
  have len : (routes d.shape route).length = d.shape.rows.length := by simp [routes]
  have alen : (d.shape.rows.zipIdx.map fun (r,j) => a j r).length = d.shape.rows.length := by simp
  have split (ix : List Expr) (vs : Bills) := pieces k route m D S d.params
    (d.shape.indices.take d.params) (ix.take d.params) a d.shape.rows.zipIdx vs
  have bits : (d.shape.rows.zipIdx.map fun t => route t.1) = routes d.shape route := by
    apply List.ext_getElem?
    intro i
    simp [routes,Option.map_map,Function.comp_def]
  simp only [bits] at split
  unfold TermOK Judgment runFold
  rw [atElim]
  constructor
  · rintro ⟨t,h,budget⟩
    obtain ⟨ix,tx,e,eq⟩ := (FamilyStates.Iota.elim_iff found).mp t
    cases h with
    | useElim fd _ _ um ux bs =>
      cases fd.symm.trans found
      obtain ⟨size,slots⟩ := (split _ _).mp ⟨e.methods,bs⟩
      refine ⟨ix,_,⟨tx,e.size,e.bare,e.motive,eq,⟨_,um⟩,⟨_,ux,rfl⟩,budget,by simpa using size⟩,?_⟩
      intro i r hr
      exact slots i r i (by simp [hr])
  · rintro ⟨ix,vs,⟨tx,sz,idle,mt,eq,⟨_,um⟩,⟨_,ux,rfl⟩,budget,size⟩,slots⟩
    have parts := (split ix vs).mpr (by
      refine ⟨by simpa using size,?_⟩
      intro i r j' h
      simp at h
      obtain ⟨_,hr,rfl,rfl⟩ := h
      exact slots i _ hr)
    exact ⟨(FamilyStates.Iota.elim_iff found).mpr
      ⟨ix,tx,⟨found,len,by simp,sz,idle,mt,parts.1⟩,eq⟩,
      .useElim found len alen um ux parts.2,budget⟩

/-- The same written arms must pass typing, linear usage and the row equations.
The behavioral specification concerns the raw fold on valid constructor trees. -/
def CanEliminate :=
  ∃ a u, TermOK D S (runFold k d.shape route m a x) A u ∧
    Good k d.shape route m valid spec a

/-- Choose one compatible bill list before choosing the individual arms. -/
theorem canEliminate_iff (found : D.sig.find k = some d)
    (cl : Closed k d.shape route valid) :
    CanEliminate k route m valid spec D S d x A ↔
    ∃ u ix vs, Header k m D S d x A u ix vs ∧
      ∀ j, ∃ b, Slot k route m D S d ix vs j b ∧ Local k d.shape route valid spec j b := by
  constructor
  · rintro ⟨a,cost,t,g⟩
    obtain ⟨ix,vs,h,slots⟩ := (termRows k route m D S d x A cost found a).mp t
    exact ⟨cost,ix,vs,h,fun j => ⟨a j,slots j,(rowIff _ _ _ _ _ _ _ cl).mp g j⟩⟩
  · rintro ⟨cost,ix,vs,h,each⟩
    obtain ⟨a,all⟩ := Classical.skolem.mp each
    exact ⟨a,cost,(termRows k route m D S d x A cost found a).mpr
      ⟨ix,vs,h,fun j => (all j).1⟩,
      (rowIff _ _ _ _ _ _ _ cl).mpr fun j => (all j).2⟩
#print axioms termRows
#print axioms canEliminate_iff

abbrev under (S : Scope) (T : Expr) := S.bind ⟨linear,S.at_ T⟩

/-- Arbitrary linear clients, including dependent result types. -/
def allowed (T p : Expr) := ∃ u, TermOK D S p (.pi .once linear T A) u

theorem linear_iff (T e : Expr) :
    allowed D S A T (.lam .once linear T e) ↔
    Yuta.Typing.TypeOf D.sig S.ctx (S.at_ T) ∧ (∃ v, Admit D S false T v) ∧
    ∃ w, TermOK D (under S T) e A w := by
  unfold allowed TermOK Judgment
  rw [atLam,atPi]
  constructor
  · rintro ⟨_,t,h,budget⟩
    obtain ⟨_,o,eq⟩ := Yuta.Typing.Types.origin t
    cases o with
    | lam dom body =>
      cases h with
      | useLam _ ann use fits =>
        refine ⟨⟨_,dom⟩,⟨_,ann⟩,_,.conv body eq.pi.2.2.2,use,?_⟩
        intro i b hb
        cases i with
        | zero =>
          have same : (⟨linear,.univ 0⟩ : Binder) = b := Option.some.inj hb
          subst b
          exact (fits rfl).1
        | succ i => exact budget i b hb
  · rintro ⟨⟨_,dom⟩,⟨_,ann⟩,v,body,use,budget⟩
    exact ⟨tail v,.lam dom body,.useLam (by intro h; cases h) ann use
      (fun _ => ⟨budget 0 _ rfl,by intro h; cases h⟩),fun i b hb => budget (i+1) b hb⟩

/-- A linear function whose body is one fold. A is written under the binder.
The specification is on raw trees, so open ambient names stay symbolic. -/
def Operation (ix : List Expr) :=
  let T := Expr.fam k ix
  ∃ a w, TermOK D S (.lam .once linear T (runFold k d.shape route m a (.var 0)))
    (.pi .once linear T A) w ∧ Good k d.shape route m valid spec a

/-- No independence hypothesis on typing or usage is required. -/
theorem operation_iff (found : D.sig.find k = some d)
    (cl : Closed k d.shape route valid) (ix : List Expr) :
    Operation k route m valid spec D S d A ix ↔
    let T := Expr.fam k ix
    let B := under S T
    Yuta.Typing.TypeOf D.sig S.ctx (S.at_ T) ∧ (∃ v, Admit D S false T v) ∧
    ∃ u is vs, Header k m D B d (.var 0) A u is vs ∧
      ∀ j, ∃ b, Slot k route m D B d is vs j b ∧ Local k d.shape route valid spec j b := by
  dsimp only
  rw [← canEliminate_iff k route m valid spec D _ d (.var 0) A found cl]
  constructor
  · rintro ⟨a,w,t,g⟩
    obtain ⟨ty,ann,_,body⟩ := (linear_iff D S A _ _).mp ⟨w,t⟩
    exact ⟨ty,ann,a,_,body,g⟩
  · rintro ⟨ty,ann,a,w,body,g⟩
    obtain ⟨v,t⟩ := (linear_iff D S A _ _).mpr ⟨ty,ann,w,body⟩
    exact ⟨a,v,t,g⟩
#print axioms operation_iff
end Study

section
open Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission

theorem familyUnmarked {d : Sig} {k f} (h : d.find k = some f) (no : f.share = none)
    (free : Nat → Bool) (xs : List Expr) : ¬ Copyable d free (.fam k xs) := by
  rintro ⟨_,p,c⟩
  obtain ⟨_,rfl,_⟩ := starFam p
  simp [Yuta.Admission.copies,h,no] at c

theorem familyShared {d : Sig} {k f} (h : d.find k = some f) (yes : f.share = some [])
    (free : Nat → Bool) (xs : List Expr) : Copyable d free (.fam k xs) :=
  ⟨_,.refl,by simp [Yuta.Admission.copies,h,yes]⟩

#print axioms familyUnmarked

#print axioms familyShared
end

namespace Generate
open Yuta.Term
def bit := Expr.fam "Bit" []
def one := Expr.fam "One" []
def unit := Expr.intro "One" 0 []
def b (i : Nat) := Expr.intro "Bit" i []
def pair (a : Expr) := Expr.sigma linear linear a a
def mk (a x y : Expr) := Expr.pack (pair a) x y

/-! Constant results on unindexed families. The motive and the return
type are the same closed expression under their respective binders. -/
section
variable (D : Yuta.Admission.Fams) (S : Yuta.Admission.Scope) (d : Yuta.Typing.Decl)
    (k : String) (route : Row → List Bool) (valid : Expr → Prop)

abbrev capability (out : Expr) (spec : Expr → Expr) :=
  Study.Operation k route (.lam .many .index (.fam k []) out) valid spec D S d out []

abbrev canDuplicate :=
  capability D S d k route valid (pair (.fam k [])) (fun x => mk (.fam k []) x x)

abbrev canConsume :=
  capability D S d k route valid one (fun _ => unit)

def canDistinguish (x y : Expr) :=
  valid x ∧ valid y ∧ Tree k (Study.routes d.shape route) x ∧ Tree k (Study.routes d.shape route) y ∧
  ∃ q : Expr → Bool, q x ≠ q y ∧ capability D S d k route valid bit (fun z => b (q z).toNat)

/-- A separating specification yields a single well-typed program with
non-convertible results on the two constructor trees. -/
theorem distinguishWitness {x y : Expr} (h : canDistinguish D S d k route valid x y) :
    let T := Expr.fam k []
    let fold := Study.runFold k d.shape route (.lam .many .index T bit)
    ∃ a w, Yuta.Admission.TermOK D S (.lam .once linear T (fold a (.var 0)))
      (.pi .once linear T bit) w ∧ ¬ Join (fold a x) (fold a y) := by
  obtain ⟨vx,vy,tx,ty,q,ne,a,w,t,g⟩ := h
  refine ⟨a,w,t,fun same => ?_⟩
  have eq := (g x tx vx).symm.trans (same.trans (g y ty vy))
  have tags := answers eq
    (show computeAt 10 (b (q x).toNat) = .ok (b (q x).toNat) from rfl)
    (show computeAt 10 (b (q y).toNat) = .ok (b (q y).toNat) from rfl)
  cases hx : q x <;> cases hy : q y <;> simp [hx,hy,b] at ne tags

#print axioms distinguishWitness
end

def caseB (a l r x : Expr) := Expr.elim "Bit" [[],[]] (.lam .many .index bit a) [l,r] x
def seq1 (a x y : Expr) := Expr.elim "One" [[]] (.lam .many .index one a) [y] x
open FamilyStates.Iota (child bits mask generated)
def supported (f : Family) := f.indices.isEmpty && f.rows.all fun r =>
  r.result.isEmpty && r.fields.all fun
    | .stored t => t.mode == linear && t.ty == bit
    | .child m ix => m == linear && ix.isEmpty
abbrev Slots := List (Field × Expr)

def build (name : String) (f : Family) (recursing : Bool) (out : Expr)
    (body : Nat → Slots → Expr) : E (Expr → Expr) := do
  unless supported f do throw "unsupported field or index"
  let m := Expr.lam .many .index (.fam name []) out
  let arms := f.rows.zipIdx.map fun (r,j) =>
    let s := (generated name m r recursing).val
    s.abstractBody (body j (r.fields.zip s.slots))
  return .elim name (f.rows.map (mask recursing)) m arms

theorem build_iff (name f recursing out body) :
    (∃ op, build name f recursing out body = .ok op) ↔ supported f = true := by
  cases h : supported f <;> simp [build,h]
  · intro x e; cases e
  · exact ⟨_,rfl⟩

def dropBit (x : Expr) := caseB one unit unit x

def sequenceFields {I : Type} (A : Expr) (xs : List I) (p : I → Expr) (answer : Expr) :=
  xs.foldr (fun i t => seq1 A (p i) t) answer

def pay (drop : Expr → Expr) (i : Field × Expr) :=
  if child i.1 then drop i.2 else dropBit i.2

abbrev charge := pay id
def dropBody (xs : Slots) := sequenceFields one xs charge unit
def queryBody (xs : Slots) (i : Nat) (drop : Expr → Expr) (answer : Expr) :=
  sequenceFields bit (xs.zipIdx.filter fun z => z.2 != i) (fun z => pay drop z.1) answer

def consume (name : String) (f : Family) :=
  build name f true one fun _ xs => dropBody xs

def duplicate (name : String) (f : Family) :=
  let ty := Expr.fam name []
  build name f true (pair ty) fun j xs =>
    let node := fun offset => Expr.intro name j ((List.range xs.length).reverse.map fun i => .var (2*i+offset))
    xs.zipIdx.foldr (fun ((a,x),i) r =>
      let v := lift (2*i) x
      let y := if child a then v else caseB (pair bit) (mk bit (b 0) (b 0)) (mk bit (b 1) (b 1)) v
      .split y (pair ty) r) (mk ty (node 1) (node 0))

def probe (name : String) (f : Family) (tag : Nat) : List Nat → E (Expr → Expr)
  | [] => do
    let drop ← consume name f
    build name f false bit fun j xs =>
      sequenceFields bit xs (pay drop) (b (j == tag).toNat)
  | i::ps => do
    let drop ← consume name f
    let next ← probe name f tag ps
    build name f false bit fun _ xs =>
      let answer := match xs[i]? with
        | none => b 0
        | some (a,x) => if child a then next x else x
      queryBody xs i drop answer

open Study

def N := Expr.fam "N" []
def zeroN := Expr.intro "N" 0 []
def succN (x : Expr) := Expr.intro "N" 1 [x]
def shapeN : Family := ⟨[],[⟨[],[]⟩,⟨[.child linear []],[]⟩]⟩
def value (g : E (Expr → Expr)) (t : Expr) := (g.toOption.getD id) t
def armN (ty step : Expr) := Expr.lam .once .index N (.lam .once linear (.app (.lam .many .index N ty) (.var 0)) step)

private theorem buildNat (ty : Expr) (body : Nat → Slots → Expr)
    (closed : mapVars (fun d i => .var (i+1+d)) 1 ty = ty) :
    build "N" shapeN true ty body = .ok (Expr.elim "N" [[],[true]] (.lam .many .index N ty)
      [body 0 [],armN ty (body 1 [(.child linear [],.var 0)])]) := by
  simp [build,shapeN,supported,mask,child,FamilyStates.Iota.generated_eq,Except.toOption,grow,
    Branch.arg,Branch.push,Binder.descend,Branch.ih,Branch.abstractBody,linear,armN,N,
    subst,apps,keep,YutaUsage.unrestricted,pure,Except.pure]
  simp [lift,mapVars,closed]

theorem unary (g : E (Expr → Expr)) (ty first step : Expr) (spec : Expr → Expr)
    (builds : g = .ok (Expr.elim "N" [[],[true]] (.lam .many .index N ty) [first,armN ty step]))
    (base : Join first (spec zeroN))
    (more : ∀ x, Join (apps (armN ty step) [x,spec x]) (spec (succN x))) :
    ∀ x, Tree "N" (routes shapeN bits) x → Join (value g x) (spec x) := by
  let a := fun (i : Nat) (_ : Row) => if i == 0 then first else armN ty step
  have law : Good "N" shapeN bits (.lam .many .index N ty) (fun _ => True) spec a := by
    apply (rowIff _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ => trivial)).mpr
    intro j r xs hr tr _
    cases tr with
    | node h w sub =>
      change [[],[true]][j]? = _ at h
      match j with
      | 0 =>
        simp at h; subst_vars
        have eq := List.eq_nil_of_length_eq_zero w.symm
        subst xs; exact base
      | 1 =>
        simp at h; cases hr; subst_vars
        match xs with
        | [x] => exact more x
        | [] => cases w
        | _::_::_ => cases w
      | n+2 => simp at h
  rw [builds]
  exact fun x t => law x t trivial
def rebuild (x : Expr) := mk N x x
def stepD := Expr.split (.var 0) (pair N) (mk N (succN (.var 1)) (succN (.var 0)))

theorem dupN : ∀ x, Tree "N" (routes shapeN bits) x →
    Join (value (duplicate "N" shapeN) x) (rebuild x) := by
  refine unary (duplicate "N" shapeN) (pair N) (rebuild zeroN) stepD rebuild ?build (.refl _) ?_
  case build =>
    simp [duplicate,buildNat,pair,mk,rebuild,stepD,succN,zeroN,N,child,lift,mapVars]
  intro x
  change Join (.app (.app (armN (pair N) stepD) x) (rebuild x)) _
  unfold armN
  refine ((Par.app (Par.beta (.same _) (.same _)) (.same _)).join).trans ?_
  simp only [stepD,mk,pair,N,succN,subst,mapVars,List.map_cons,List.map_nil]
  refine (Par.beta (.same _) (.same _)).join.trans ?_
  simp [subst,mapVars,lift_zero]
  have p : step (.split (rebuild x) (pair N) (mk N (succN (.var 1)) (succN (.var 0)))) =
       some (rebuild (succN x)) := by simp [step,subst,mapVars,lift_zero,rebuild,mk,N,pair,succN]
  exact (headPar p).join

#print axioms dupN

theorem consumeN : ∀ x, Tree "N" (routes shapeN bits) x →
    Join (value (consume "N" shapeN) x) unit := by
  refine unary (consume "N" shapeN) one unit (seq1 one (.var 0) unit) (fun _ => unit) ?build (.refl _) ?_
  case build =>
    simp [consume,buildNat,one,dropBody,sequenceFields,charge,pay,child,mapVars]
  intro x
  unfold armN
  change Join (.app (.app _ x) unit) _
  refine ((Par.app (Par.beta (.same _) (.same _)) (.same _)).join).trans ?_
  simp [seq1,one,unit,subst,mapVars]
  refine (Par.beta (.same _) (.same _)).join.trans ?_
  simp [subst,mapVars,lift_zero]
  exact (headPar (show step (seq1 one unit unit) = some unit from rfl)).join

#print axioms consumeN

def pos := build "N" shapeN true bit fun j xs =>
  if j == 0 then b 0 else caseB bit (b 1) (b 1) ((xs[0]?.map Prod.snd).getD unit)
def answer : Expr → Expr | .intro _ 1 _ => b 1 | _ => b 0

theorem posN : ∀ x, Tree "N" (routes shapeN bits) x →
    Join (value pos x) (answer x) := by
  refine unary pos bit (b 0) (caseB bit (b 1) (b 1) (.var 0)) answer ?build (.refl _) ?_
  case build =>
    simp [pos,buildNat,bit,mapVars]
  intro x
  unfold armN
  change Join (.app (.app _ x) (answer x)) _
  refine ((Par.app (Par.beta (.same _) (.same _)) (.same _)).join).trans ?_
  simp [caseB,bit,b,subst,mapVars]
  refine (Par.beta (.same _) (.same _)).join.trans ?_
  simp [subst,mapVars,lift_zero]
  change Join (caseB bit (b 1) (b 1) (answer x)) (b 1)
  unfold answer
  split
  · exact (headPar (show step (caseB bit (b 1) (b 1) (b 1)) = some (b 1) from rfl)).join
  · exact (headPar (show step (caseB bit (b 1) (b 1) (b 0)) = some (b 1) from rfl)).join

#print axioms posN

def num : Nat → Expr | 0 => zeroN | n+1 => succN (num n)

theorem treeNum (n) : Tree "N" (routes shapeN bits) (num n) := by
  induction n with
  | zero => exact .node (bits:=[]) rfl rfl (by simp)
  | succ n ih =>
    apply Tree.node (bits:=[true]) rfl rfl
    intro x h
    simp at h
    subst x; exact ih

def prev := build "N" shapeN false N fun j xs =>
  if j == 0 then zeroN else (xs[0]?.map Prod.snd).getD unit
def predArm := Expr.lam .once linear N (.var 0)

theorem prevLaw : prev = .ok (Expr.elim "N" [[],[false]] (.lam .many .index N N) [zeroN,predArm]) := by
    simp [prev, predArm, build, shapeN, supported, mask, child, FamilyStates.Iota.generated_eq, Except.toOption, grow,
      Branch.arg, Branch.push, Field.binding, Branch.abstractBody, linear, zeroN, N, lift,
      subst, mapVars, pure, Except.pure]
    try rfl

theorem prevN (n) : Join (value prev (num n)) (num (n-1)) := by
  rw [prevLaw]
  cases n with
  | zero => exact (headPar (show step (.elim "N" [[],[false]] (.lam .many .index N N) [zeroN,predArm] zeroN) = some zeroN from rfl)).join
  | succ n =>
    refine (headPar (show step (.elim "N" [[],[false]] (.lam .many .index N N) [zeroN,predArm] (succN (num n))) = some (.app predArm (num n)) from rfl)).join.trans ?_
    refine (Par.beta (.same _) (.same _)).join.trans ?_
    simp [subst,mapVars,lift_zero,Join.refl]

#print axioms build_iff

theorem buildCtx (k f r o body) : Context (value (build k f r o body)) := by
  unfold build
  simp only [bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals unfold value <;> intros u v h <;> first | exact h | exact .elim (.same _) (.same _) h

def ask : Nat → Expr → Expr
 | 0 => value pos
 | i+1 => fun x => ask i (value prev x)

theorem askCtx (i) : Context (ask i) := by
  induction i with
  | zero => exact buildCtx _ _ _ _ _
  | succ i ih => exact ih.comp (buildCtx _ _ _ _ _)

theorem askLaw (i n : Nat) : Join (ask i (num n)) (b (if i < n then 1 else 0)) := by
  induction i generalizing n with
  | zero =>
    have h := posN _ (treeNum n)
    cases n <;> exact h
  | succ i ih =>
    refine ((prevN n).map _ (askCtx i)).trans ((ih (n-1)).trans ?_)
    rw [show (if i < n-1 then 1 else 0 : Nat) = (if i+1 < n then 1 else 0) by split <;> split <;> omega]
    exact .refl _

#print axioms askLaw

def Separates (p : Nat → Prop) :=
  ∀ n m : Nat, (∀ i, p i → Join (ask i (num n)) (ask i (num m))) → n = m

theorem leastAsk : Yuta.Minimality.Least Separates id (fun _ => True) := by
  constructor
  · have lt (n m : Nat) (h : n < m) (s : Join (ask n (num n)) (ask n (num m))) : False := by
      have eq := (askLaw n n).symm.trans (s.trans (askLaw n m))
      simp only [ite_eq_right (Nat.lt_irrefl _),ite_eq_left h] at eq
      have bad := answers eq (show computeAt 10 (b 0) = .ok (b 0) from rfl)
        (show computeAt 10 (b 1) = .ok (b 1) from rfl)
      cases bad
    intro n m e
    rcases Nat.lt_trichotomy n m with l|l|l
    · exact (lt n m l (e n trivial)).elim
    · exact l
    · exact (lt m n l (e m trivial).symm).elim
  · intro p h i _
    change p i
    apply Classical.byContradiction
    intro no
    have bad := h i (i+1) (by
      intro j hj
      have ne : j ≠ i := fun e => no (e ▸ hj)
      refine (askLaw j i).trans (Join.trans ?_ (askLaw j (i+1)).symm)
      rw [show (if j < i then 1 else 0 : Nat) = (if j < i+1 then 1 else 0) by split <;> split <;> omega]
      exact .refl _)
    omega

#print axioms leastAsk

/-! Finite checks. Every column must separate some pair on its own
when the other columns agree. This is relative to the chosen probes. -/
open Surface Yuta.Admission
def R := Field.child linear []
def B := Field.stored ⟨linear,bit⟩
def shape (rs : List (List Field)) : Family := ⟨[],rs.map (fun r => ⟨r,[]⟩)⟩
def z := Expr.intro "T" 0 []
def node (xs : List Expr) := Expr.intro "T" 1 xs
def samples (fields : List Field) : Nat → List Expr
  | 0 => [z]
  | n+1 =>
    let smaller := samples fields n
    let args := fields.foldr (fun fld acc =>
      (if child fld then smaller else [b 0,b 1]).flatMap fun x => acc.map (x :: ·)) [[]]
    z::args.map node
def paths (fs : List Field) : Nat → List (List Nat)
  | 0 => []
  | n+1 => [] :: fs.zipIdx.flatMap fun (fld,j) =>
    if child fld then (paths fs n).map (j :: ·) else [[j]]

def trial (fs : List Field) (depth : Nat) : Option (Nat × Nat × List Bool) := do
  let f := shape [[],fs]
  let d ← (default : Kernel).push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "One" true false ⟨[],[⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "T" false false f none)
  if h : d.module.items.all (·.body.isSome) then
    let whole : Whole d.module.items := List.all_eq_true.mp h
    let ty := Expr.fam "T" []
    let wrap := fun (op : Expr → Expr) => Expr.lam .once linear ty (op (.var 0))
    let check := fun t a => (d.compileCall (wrap t) (.pi .once linear ty a)).isSome
    let run := fun t a =>
      match d.compileCall t a with
      | none => none
      | some c => (d.directAt whole c 1024 >>= Machine.viewAt d.families 1024).toOption
    let ts := samples fs depth
    let ps ← (paths fs depth).mapM fun p => (probe "T" f 1 p).toOption
    let dup ← (duplicate "T" f).toOption
    let drop ← (consume "T" f).toOption
    let call := fun op t a => run (.app (wrap op) t) a
    let profiles := ts.map fun x => ps.map fun op => match call op x bit with
      | some (.node _ j []) => j
      | _ => 2
    return (ts.length, ps.length, [check dup (pair ty),check drop one,ps.all (fun t => check t bit),
      ts.all fun t => match run t ty with
        | none => false
        | some v => call dup t (pair ty) == some (.pair [v,v]),
      ts.all fun t => match call drop t one with | some (.node _ 0 []) => true | _ => false,
      profiles.all fun p => p.all (· < 2),
      profiles.eraseDups.length == ts.length,
      (List.range ps.length).all fun i => (profiles.map (fun p => p.eraseIdx i)).eraseDups.length < ts.length])
  else none
#guard trial [R] 5 == some (6, 5, List.replicate 8 true)
#guard trial [R,R] 3 == some (26, 7, List.replicate 8 true)
#guard trial [B,R] 3 == some (15, 6, List.replicate 8 true)
#guard trial [R,B,R] 2 == some (19, 6, List.replicate 8 true)

def unaryChecks : Option (List Bool) := do
  let d ← (default : Kernel).push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "One" true false ⟨[],[⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "N" false false shapeN none)
  let ty := Expr.fam "N" []
  let wrap := fun (op : Expr → Expr) => Expr.lam .once linear ty (op (.var 0))
  let check := fun t a => (d.compileCall (wrap t) (.pi .once linear ty a)).isSome
  return [check (value (duplicate "N" shapeN)) (pair N),check (value (consume "N" shapeN)) one, (List.range 16).all (fun i => check (ask i) bit)]

#guard unaryChecks == some [true,true,true]
end Generate

namespace Fields
open Yuta.Admission Yuta.Typing
open YutaUsage (Fits)
variable (D : Fams)

def Checked (S : Scope) (e T : Expr) (u : Uses) :=
  Yuta.Typing.Types D.sig S.ctx (S.at_ e) T ∧ Admit D S true e u

/-- Oldest first. A recursive field contributes its original and its IH. -/
def Check (e : Expr) : Ctx → Scope → Expr → Uses → Prop
  | [], S, T, u => Checked D S e T u
  | b::bs, S, T, u =>
    let a := S.at_ b.ty
    Yuta.Typing.TypeOf D.sig S.ctx a ∧ Asks D.sig S.ctx ⟨b.mode,a⟩ ∧
    (∃ w, Admit D S false b.ty w) ∧
    ∃ R v, Join (.pi .once b.mode a R) T ∧ tail v = u ∧ Fits b.mode (v 0) ∧
      Check e bs (S.bind ⟨b.mode,a⟩) R v

theorem check_iff (e : Expr) (bs : Ctx) (S : Scope) (T : Expr) (u : Uses) :
    Checked D S (bs.foldr (fun b t => .lam .once b.mode b.ty t) e) T u ↔
    Check D e bs S T u := by
  induction bs generalizing S T u with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    rw [List.foldr_cons,Check]
    unfold Checked
    rw [atLam]
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨_,o,eq⟩ := Yuta.Typing.Types.origin t
      cases o with
      | lam dom body =>
        cases h with
        | useLam ask ann use fits =>
          exact ⟨⟨_,dom⟩,ask,⟨_,ann⟩,_,_,eq,rfl,(fits rfl).1,(ih ..).mp ⟨body,use⟩⟩
    · rintro ⟨⟨_,dom⟩,ask,⟨_,ann⟩,R,v,eq,rfl,fits,h⟩
      obtain ⟨body,use⟩ := (ih ..).mpr h
      exact ⟨.conv (.lam dom body) eq,.useLam ask ann use (fun _ => ⟨fits,by intro h; cases h⟩)⟩

theorem one_iff (k : String) (route : Row → List Bool) (m : Expr) (S : Scope)
    (n : Nat) (Ps ps : List Expr) (r : Row) (j : Nat) (s : Branch) (e : Expr) (v : Study.Bill) :
    Study.One k route m D S n Ps ps r j (s.abstractBody e) v ↔
    ∃ t qs m' z, Yuta.Typing.branchScope n k ps r (route r) (S.at_ m) = .ok t ∧
      Yuta.Typing.branchScope n k qs r (route r) m' = .ok z ∧
      Idle n (S.at_ (s.abstractBody e)) ∧ z.recursive = v.1 ∧
      Check D e s.ctx.reverse S (given .once [] Ps ps (t.expected k j r (S.at_ m))) v.2 := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | branch sc idle ty _ =>
      cases h with
      | useBranch uc use _ =>
        refine ⟨_,_,_,_,sc,uc,idle,rfl,(check_iff ..).mp ?_⟩
        rw [List.foldr_reverse]
        exact ⟨ty,use⟩
  · obtain ⟨modes,u⟩ := v
    rintro ⟨t,qs,m',z,sc,uc,idle,eq,h⟩
    change z.recursive = modes at eq
    subst modes
    have p := (check_iff ..).mpr h
    rw [List.foldr_reverse] at p
    exact ⟨.branch sc idle p.1 .empty,.useBranch uc p.2 .useEmpty⟩

open Yuta.Minimality
def enter : Ctx → Scope → Scope
  | [],S => S
  | b::bs,S => enter bs (S.bind ⟨b.mode,S.at_ b.ty⟩)

theorem body (ok : Ready D.sig) {S : Scope} (ctx : Yuta.Admission.Known D S) {e T u bs}
    (h : Check D e bs S T u) :
    let B := enter bs S
    Nonempty (Yuta.Admission.Known D B) ∧ ∃ R v, Checked D B e R v ∧
      (∀ i b, bs.reverse[i]? = some b → Fits b.mode (v i)) ∧
      (∀ i, v (i + bs.length) = u i) := by
  induction bs generalizing S T u with
  | nil => exact ⟨⟨ctx⟩,T,u,h,by simp,fun _ => rfl⟩
  | cons b bs ih =>
    rw [Check] at h
    obtain ⟨dom,_,_,R,w,_,rfl,paid,rest⟩ := h
    obtain ⟨c,R',v,t,bound,shift⟩ := ih (ctx.bind ok ⟨b.mode,S.at_ b.ty⟩ dom) rest
    refine ⟨c,R',v,t,?_,?_⟩
    · intro i a eq
      rw [List.reverse_cons] at eq
      by_cases lt : i < bs.reverse.length
      · rw [List.getElem?_append_left lt] at eq
        exact bound i a eq
      rw [List.getElem?_append_right (by omega)] at eq
      simp at eq lt
      have len := List.getElem?_eq_some_iff.mp eq
      have one := len.choose
      simp at one
      have z : i - bs.length = 0 := by omega
      rw [z] at eq
      have e1 : b = a := Option.some.inj eq
      subst a
      have e2 : i = 0 + bs.length := by omega
      rw [e2,shift]
      exact paid
    · intro i
      rw [List.length_cons,show i + (bs.length+1) = i+1+bs.length by omega,shift]
      rfl

theorem leastBody (ok : Ready D.sig) {S : Scope} (ctx : Yuta.Admission.Known D S) {e T u bs}
    (h : Check D e bs S T u) :
    let B := enter bs S
    ∃ v, (∀ i b, bs.reverse[i]? = some b → Fits b.mode (v i)) ∧
      (∀ i, v (i + bs.length) = u i) ∧
      Least (supports D B true e) (holdsRight (S := B)) (rights B v) := by
  obtain ⟨⟨known⟩,_,v,⟨t,p⟩,paid,shift⟩ := body D ok ctx h
  exact ⟨v,paid,shift,(Yuta.Minimality.derivation (walk ok known e) t p).1⟩

/-- The minimal rights for all field binders and captures of the written
branch body. The original outer usage is recovered by skipping the binders. -/
theorem leastArm (ok : Ready D.sig) {S : Scope} (ctx : Yuta.Admission.Known D S)
    {k route m n Ps ps r j v} {s : Branch} {e : Expr}
    (arm : Study.One k route m D S n Ps ps r j (s.abstractBody e) v) :
    let B := enter s.ctx.reverse S
    ∃ w, (∀ i b, s.ctx[i]? = some b → Fits b.mode (w i)) ∧
      (∀ i, w (i + s.ctx.length) = v.2 i) ∧
      Least (supports D B true e) (holdsRight (S := B)) (rights B w) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := (one_iff D k route m S n Ps ps r j s e v).mp arm
  simpa only [List.reverse_reverse,List.length_reverse] using leastBody D ok ctx h

open Generate

/-! Calculation on a fixed row. Inputs can be open. A minimum below
compares component results, not arbitrary implementations of a type. -/

private theorem force {start stop : Expr} (path : Star start stop)
    {k j xs} (fin : stop = .intro k j xs)
    {m x y} (src : start = .elim "One" [[]] m [y] x) :
    Join x unit ∧ Join y stop := by
  induction path generalizing m x y with
  | refl => subst_vars; cases src
  | cons p rest ih =>
    subst src
    cases p with
    | elim pm ps px =>
      cases ps with
      | cons py tail =>
        cases tail
        obtain ⟨a,b⟩ := ih fin rfl
        exact ⟨px.join.trans a,py.join.trans b⟩
    | @iota _ _ _ _ _ _ i _ _ _ _ pm ps args arm bits len =>
      cases i with
      | succ => simp at bits
      | zero =>
        simp at bits
        subst_vars
        simp at len
        subst_vars
        cases args <;> try simp at len
        cases ps with
        | cons py tail =>
          cases tail
          simp at arm
          subst_vars
          exact ⟨.refl _,py.join.trans rest.join⟩

theorem seq_iff (A x y : Expr) (k : String) (j : Nat) (xs : List Expr) :
    Join (seq1 A x y) (.intro k j xs) ↔ Join x unit ∧ Join y (.intro k j xs) := by
  constructor
  · rintro ⟨z,p,q⟩
    obtain ⟨_,eq,_⟩ := Yuta.Admission.Many.starIntro q
    obtain ⟨a,b⟩ := force p eq (m := .lam .many .index one A) (x := x) (y := y) rfl
    exact ⟨a,b.trans q.join.symm⟩
  · rintro ⟨hx,hy⟩
    exact (hx.map (fun v => seq1 A v y) (fun p => .elim (.same _) (.same _) p)).trans
      ((headPar (show step (seq1 A unit y) = some y from rfl)).join.trans hy)

private theorem packed {s x y t} (p : Star (.pack s x y) t) :
    ∃ a b c, t = .pack a b c ∧ Star x b ∧ Star y c := by
  generalize eq : Expr.pack s x y = z at p
  induction p generalizing s x y with
  | refl => exact ⟨_,_,_,eq.symm,.refl,.refl⟩
  | cons h _ ih =>
    subst eq
    cases h with
    | pack _ l r =>
      obtain ⟨_,_,_,eq,u,v⟩ := ih rfl
      exact ⟨_,_,_,eq,.cons l u,.cons r v⟩

theorem pair_iff (A x y l r : Expr) :
    Join (mk A x y) (mk A l r) ↔ Join x l ∧ Join y r := by
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨_,_,_,rfl,a,b⟩ := packed p
    obtain ⟨_,_,_,eq,c,d⟩ := packed q
    cases eq
    exact ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩
  · rintro ⟨a,b⟩
    exact (a.map (fun v => mk A v y) (fun h => .pack (.same _) h (.same _))).trans
      (b.map (mk A l) (fun h => .pack (.same _) (.same _) h))

variable {I : Type}

theorem intro_iff (k : String) (j : Nat) (xs : List I) (f g : I → Expr) :
    Join (.intro k j (xs.map f)) (.intro k j (xs.map g)) ↔ ∀ i ∈ xs, Join (f i) (g i) := by
  have fields : Meet (xs.map f) (xs.map g) ↔ ∀ i ∈ xs, Join (f i) (g i) := by
    induction xs with
    | nil => exact ⟨by simp,fun _ => .nil⟩
    | cons i xs ih =>
      simp only [List.map_cons,List.forall_mem_cons]
      constructor
      · intro p; cases p with | cons h t => exact ⟨h,ih.mp t⟩
      · exact fun h => .cons h.1 (ih.mpr h.2)
  exact ⟨fun p => fields.mp (Yuta.Admission.Many.meetIntro p).2.2,
    fun p => (fields.mpr p).map (.intro k j) (fun h => .intro h)⟩

def copiesOf (k : String) (j : Nat) (xs : List I) (p : I → Expr × Expr) :=
  mk (.fam k []) (.intro k j (xs.map fun i => (p i).1))
                 (.intro k j (xs.map fun i => (p i).2))

theorem copies_iff (k : String) (j : Nat) (xs : List I) (p : I → Expr × Expr) (orig : I → Expr) :
    Join (copiesOf k j xs p) (copiesOf k j xs (fun i => (orig i,orig i))) ↔
    ∀ i ∈ xs, Join (p i).1 (orig i) ∧ Join (p i).2 (orig i) := by
  unfold copiesOf
  rw [pair_iff,intro_iff,intro_iff]
  exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,
    fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩

theorem finish_iff (A : Expr) (xs : List I) (p : I → Expr) (answer : Expr)
    (k : String) (j : Nat) :
    Join (sequenceFields A xs p answer) (.intro k j []) ↔
    (∀ i ∈ xs, Join (p i) unit) ∧ Join answer (.intro k j []) := by
  induction xs with
  | nil => simp [sequenceFields]
  | cons i xs ih =>
    change Join (seq1 A (p i) (sequenceFields A xs p answer)) _ ↔ _
    rw [seq_iff,ih,List.forall_mem_cons,and_assoc]

/-- A successful field split exposes its two outputs by the ordinary
kernel substitution. No injectivity assumption on the continuation. -/
theorem split_iff {p a l r : Expr} (h : Join p (.pack a l r)) (M e target : Expr) :
    Join (.split p M e) target ↔ Join (Yuta.Term.subst [r,l] e) target := by
  have red := (h.map (fun t => Expr.split t M e) (fun q => .split q (.same _) (.same _))).trans
    (headPar (show step (.split (.pack a l r) M e) = some (Yuta.Term.subst [r,l] e) from rfl)).join
  exact ⟨red.symm.trans,red.trans⟩

/-- Consume a child through its IH or a stored bit through its own eliminator. -/
theorem dropBody_iff (xs : Slots) :
    Join (dropBody xs) unit ↔ ∀ i ∈ xs, Join (charge i) unit :=
  (finish_iff one xs charge unit "One" 0).trans (and_iff_left (.refl _))

/-- In a path query exactly the selected slot is exempt from consumption. -/
theorem queryBody_iff (xs : Slots) (i : Nat) (drop : Expr → Expr) (answer : Expr) (tag : Nat) :
    Join (queryBody xs i drop answer) (b tag) ↔
    (∀ z ∈ xs.zipIdx, z.2 ≠ i → Join (pay drop z.1) unit) ∧ Join answer (b tag) := by
  unfold queryBody b
  rw [finish_iff]
  simp

/-- One beta step per branch binder, including induction hypotheses. -/
theorem applyFields (s : Branch) (e : Expr) (args : List Expr)
    (width : args.length = s.ctx.length) :
    Star (apps (s.abstractBody e) args)
      (run (args.foldl Yuta.Metatheory.Sub.put (plug [])) e) := by
  suffices ∀ bs : Ctx, ∀ σ : Yuta.Metatheory.Sub, args.length = bs.length →
      Star (apps (run σ (bs.foldr (fun b t => .lam .once b.mode b.ty t) e)) args)
        (run (args.foldl Yuta.Metatheory.Sub.put σ) e) by
    have p := this s.ctx.reverse (plug []) (by simpa using width)
    rw [List.foldr_reverse,runPlug,runEmpty] at p
    exact p
  intro bs
  clear width
  induction bs generalizing args with
  | nil =>
    intro σ h
    cases args with
    | nil => exact .refl
    | cons => cases h
  | cons b bs ih =>
    intro σ h
    cases args with
    | nil => cases h
    | cons x xs =>
      have rest := ih xs (Yuta.Metatheory.Sub.put σ x) (Nat.succ.inj h)
      rw [← Compute.beta] at rest
      rw [List.foldr_cons,runLam,List.foldl_cons]
      exact .cons ((Par.beta (.same _) (.same _)).spine (.same xs)) rest

theorem applied_iff (s : Branch) (args : List Expr) (width : args.length = s.ctx.length)
    (A : Expr) (xs : List I) (p : I → Expr) (answer : Expr) (k : String) (j : Nat) :
    let inst := run (args.foldl Yuta.Metatheory.Sub.put (plug []))
    Join (apps (s.abstractBody (sequenceFields A xs p answer)) args) (.intro k j []) ↔
      (∀ i ∈ xs, Join (inst (p i)) unit) ∧ Join (inst answer) (.intro k j []) := by
  intro inst
  have path := (applyFields s (sequenceFields A xs p answer) args width).join
  have eq : inst (sequenceFields A xs p answer) =
      sequenceFields (run (up (args.foldl Yuta.Metatheory.Sub.put (plug []))) A)
        xs (fun i => inst (p i)) (inst answer) := by
    clear path
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [sequenceFields,List.foldr_cons,seq1,one,inst,runElim,runLam,runFam,
        List.map_cons,List.map_nil] at ih ⊢
      rw [ih]
  rw [show Join _ _ ↔ Join (inst (sequenceFields A xs p answer)) (.intro k j []) from
    ⟨path.symm.trans,path.trans⟩,eq,finish_iff]

open Study (select leastFix)

theorem leastCopies (k : String) (j : Nat) (xs : List I) (orig : I → Expr)
    (base : I → Expr × Expr) :
    let target := fun i => (orig i,orig i)
    let succeeds := fun mask => Join (copiesOf k j xs (select base target mask))
      (copiesOf k j xs target)
    let need := fun i => i ∈ xs ∧ ¬ (Join (base i).1 (orig i) ∧ Join (base i).2 (orig i))
    Least succeeds id need ∧ ∀ i, required succeeds id i ↔ need i := by
  intro target succeeds need
  have h := leastFix (fun p => Join (copiesOf k j xs p) (copiesOf k j xs target))
    (fun i z => i ∈ xs → Join z.1 (orig i) ∧ Join z.2 (orig i))
    (fun p => copies_iff k j xs p orig) base target (.refl _)
  simpa only [Classical.not_imp] using h

theorem leastConsumption (xs : List I) (base : I → Expr) :
    let succeeds := fun mask => Join (sequenceFields one xs (select base (fun _ => unit) mask) unit) unit
    let need := fun i => i ∈ xs ∧ ¬ Join (base i) unit
    Least succeeds id need ∧ ∀ i, required succeeds id i ↔ need i := by
  intro succeeds need
  have law (p : I → Expr) : Join (sequenceFields one xs p unit) unit ↔ ∀ i ∈ xs, Join (p i) unit :=
    (finish_iff one xs p unit "One" 0).trans (and_iff_left (.refl _))
  have h := leastFix (fun p => Join (sequenceFields one xs p unit) unit) (fun i v => i ∈ xs → Join v unit) law base (fun _ => unit) ((law _).mpr fun _ _ => .refl _)
  simpa only [Classical.not_imp] using h

/-- none names the answer, some i a sibling to be consumed. -/
def answersAt (xs : List I) (tag : Nat) (p : Option I → Expr) :=
  Join (sequenceFields bit xs (fun i => p (some i)) (p none)) (b tag)

theorem leastProbe (xs : List I) (tag : Nat) (base : Option I → Expr) :
    let target : Option I → Expr := fun i => i.elim (b tag) (fun _ => unit)
    let succeeds := fun mask => answersAt xs tag (select base target mask)
    let need : Option I → Prop := fun i => i.elim (¬ Join (base none) (b tag))
      (fun j => j ∈ xs ∧ ¬ Join (base (some j)) unit)
    Least succeeds id need ∧ ∀ i, required succeeds id i ↔ need i := by
  intro target succeeds need
  let test := fun (i : Option I) (v : Expr) => i.elim (Join v (b tag)) (fun j => j ∈ xs → Join v unit)
  have law (p : Option I → Expr) : answersAt xs tag p ↔ ∀ i, test i (p i) := by
    unfold answersAt b
    rw [finish_iff]
    constructor
    · rintro ⟨all,last⟩ (_|i)
      · exact last
      · exact all i
    · exact fun h => ⟨fun i => h (some i),h none⟩
  have ok : answersAt xs tag target := (law _).mpr (by
    rintro (_|i)
    · exact Join.refl _
    · exact fun _ => Join.refl _)
  have eq : need = fun i => ¬ test i (base i) := by
    funext i
    cases i <;> simp [need,test]
  rw [eq]
  exact leastFix _ _ law base target ok

#print axioms one_iff
#print axioms leastArm
#print axioms applied_iff
#print axioms split_iff
#print axioms leastCopies
#print axioms leastConsumption
#print axioms leastProbe
end Fields


namespace Complete
open Generate Study Yuta.Minimality

/-- Branches can use stored values and one summary per recursive child.
This is the semantic condition before requiring a Yuta implementation. -/
def layer {α : Type} (q : Expr → α) (xs : List Expr) (bits : List Bool) :=
  (xs.zip bits).map fun (x,r) => if r then Sum.inr (q x) else Sum.inl x

variable (k : String) (f : Family) (route : Row → List Bool) (valid : Expr → Prop)
def node (j : Nat) (xs : List Expr) :=
  Tree k (routes f route) (.intro k j xs) ∧ valid (.intro k j xs)

theorem layer_iff {α : Type} [Inhabited α] (q : Expr → α) :
    (∃ step : Nat → List (Expr ⊕ α) → α,
      ∀ j r xs, f.rows[j]? = some r → node k f route valid j xs →
        step j (layer q xs (route r)) = q (.intro k j xs)) ↔
    ∀ j r xs ys, f.rows[j]? = some r → node k f route valid j xs →
      node k f route valid j ys → layer q xs (route r) = layer q ys (route r) →
      q (.intro k j xs) = q (.intro k j ys) := by
  constructor
  · rintro ⟨step,h⟩ j r xs ys hr hx hy eq
    exact (h j r xs hr hx).symm.trans ((congrArg (step j) eq).trans (h j r ys hr hy))
  · intro h
    classical
    let hit := fun j z xs => ∃ r, f.rows[j]? = some r ∧ node k f route valid j xs ∧ layer q xs (route r) = z
    refine ⟨fun j z => if p : ∃ xs, hit j z xs then q (.intro k j p.choose) else default,?_⟩
    intro j r xs hr hx
    have p : ∃ ys, hit j (layer q xs (route r)) ys := ⟨xs,r,hr,hx,rfl⟩
    dsimp only
    rw [dite_eq_left p]
    obtain ⟨r',hr',hy,e⟩ := p.choose_spec
    have same := Option.some.inj (hr'.symm.trans hr)
    subst r'
    exact h j r _ xs hr hy hx e

/-- Even programs outside the language cannot separate more numeral pairs. -/
theorem pairwise (p : Expr → Expr) (n m : Nat)
    (h : ¬ Join (p (num n)) (p (num m))) :
    ∃ i, ¬ Join (ask i (num n)) (ask i (num m)) := by
  apply Classical.byContradiction
  intro no
  have e := leastAsk.1 n m (fun i _ => Classical.byContradiction fun bad => no ⟨i,bad⟩)
  subst m
  exact h (.refl _)

theorem duplicate_complete (p : Expr → Expr)
    (h : ∀ n, Join (p (num n)) (rebuild (num n))) (n : Nat) :
    Join (value (duplicate "N" shapeN) (num n)) (p (num n)) :=
  (dupN _ (treeNum n)).trans (h n).symm

theorem consume_complete (p : Expr → Expr)
    (h : ∀ n, Join (p (num n)) unit) (n : Nat) :
    Join (value (consume "N" shapeN) (num n)) (p (num n)) :=
  (consumeN _ (treeNum n)).trans (h n).symm

open Yuta.Admission
abbrev Arm := Nat → Row → Expr
def fixed (e : Expr) := ∀ x, Yuta.Term.subst [x] e = e
def independent (a : Arm) :=
  ∀ j r, f.rows[j]? = some r → fixed (a j r)

def wrap (m T : Expr) (a : Arm) :=
  Expr.lam .once linear T (runFold k f route m a (.var 0))

theorem beta (m T : Expr) (a : Arm) (hm : fixed m) (ha : independent f a) (x : Expr) :
    Join (.app (wrap k f route m T a) x) (runFold k f route m a x) := by
  unfold wrap
  refine (Par.beta (.same _) (.same _)).join.trans ?_
  unfold runFold
  rw [← runPlug,runElim,runPlug,hm x]
  have eq : (f.rows.zipIdx.map fun (r,j) => a j r).map (Yuta.Term.subst [x]) =
      f.rows.zipIdx.map fun (r,j) => a j r := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨r,j⟩ mem
    exact ha j r (List.mem_zipIdx_iff_getElem?.mp mem) x
  rw [eq]
  simp [subst,mapVars,lift_zero,Join.refl]

variable (D : Fams) (S : Scope) (d : Yuta.Typing.Decl) (ix : List Expr) (A : Expr)

def agrees (p t : Expr) :=
  ∀ x, Tree k (routes f route) x → valid x → Join (.app t x) (.app p x)

/-- All competitors are arbitrary linear terms. The generated template is a
single fold with arms independent of the outer argument. -/
def Universal (m : Expr) :=
  ∀ p, allowed D S A (.fam k ix) p →
    ∃ a, independent d.shape a ∧
      allowed D S A (.fam k ix) (wrap k d.shape route m (.fam k ix) a) ∧
      agrees k d.shape route valid p (wrap k d.shape route m (.fam k ix) a)

theorem universal_iff (m : Expr) (hm : fixed m) (found : D.sig.find k = some d)
    (cl : Closed k d.shape route valid) :
    let T := Expr.fam k ix
    let B := Study.under S T
    Universal k route valid D S d ix A m ↔
    ∀ p, allowed D S A (.fam k ix) p →
      Yuta.Typing.TypeOf D.sig S.ctx (S.at_ T) ∧ (∃ w, Admit D S false T w) ∧
      ∃ u is vs, Header k m D B d (.var 0) A u is vs ∧
        ∀ j, ∃ b, (∀ r, d.shape.rows[j]? = some r → fixed (b r)) ∧
          Slot k route m D B d is vs j b ∧ Local k d.shape route valid (.app p ·) j b := by
  intro T B
  constructor
  · intro all p hp
    obtain ⟨a,ha,t,g⟩ := all p hp
    obtain ⟨dom,ann,cost,body⟩ := (linear_iff D S A T (runFold k d.shape route m a (.var 0))).mp t
    obtain ⟨is,vs,h,slots⟩ := (termRows k route m D B d (.var 0) A cost found a).mp body
    have correct : Good k d.shape route m valid (.app p ·) a :=
      fun x tr v => (beta _ _ _ _ T a hm ha x).symm.trans (g x tr v)
    exact ⟨dom,ann,cost,is,vs,h,fun j =>
      ⟨a j,ha j,slots j,(rowIff _ _ _ _ _ _ _ cl).mp correct j⟩⟩
  · intro all p hp
    obtain ⟨dom,ann,cost,is,vs,h,each⟩ := all p hp
    obtain ⟨a,arms⟩ := Classical.skolem.mp each
    have ha : independent d.shape a := fun j => (arms j).1
    have body := (termRows k route m D B d (.var 0) A cost found a).mpr
      ⟨is,vs,h,fun j => (arms j).2.1⟩
    have g := (rowIff k d.shape route m valid (.app p ·) a cl).mpr fun j => (arms j).2.2
    exact ⟨a,ha,(linear_iff D S A T _).mpr ⟨dom,ann,cost,body⟩,
      fun x tr v => (beta _ _ _ _ T a hm ha x).trans (g x tr v)⟩

def out (z : Bool) := b z.toNat

def foldBit (start : Bool) (next : Bool → Bool) :=
  Expr.elim "N" [[],[true]] (.lam .many .index N bit)
    [out start,armN bit (caseB bit (out (next false)) (out (next true)) (.var 0))]

def iterate (start : Bool) (next : Bool → Bool) : Nat → Bool
  | 0 => start
  | n+1 => next (iterate start next n)

theorem foldLaw (start : Bool) (next : Bool → Bool) (n : Nat) :
    Join (foldBit start next (num n)) (out (iterate start next n)) := by
  induction n with
  | zero => exact (headPar (show step (foldBit start next zeroN) = some (out start) from rfl)).join
  | succ n ih =>
    let body := caseB bit (out (next false)) (out (next true)) (.var 0)
    have fire : step (foldBit start next (succN (num n))) =
        some (.app (.app (armN bit body) (num n)) (foldBit start next (num n))) := rfl
    refine (headPar fire).join.trans (((Join.refl _).app ih).trans ?_)
    unfold armN
    refine ((Par.app (Par.beta (.same _) (.same _)) (.same _)).join).trans ?_
    simp [body,caseB,bit,out,b,subst,mapVars]
    refine (Par.beta (.same _) (.same _)).join.trans ?_
    simp [subst,mapVars,lift_zero]
    change Join (caseB bit (out (next false)) (out (next true)) (out (iterate start next n)))
      (out (next (iterate start next n)))
    cases iterate start next n
    · exact (headPar (show step (caseB bit (out (next false)) (out (next true)) (out false)) =
        some (out (next false)) from rfl)).join
    · exact (headPar (show step (caseB bit (out (next false)) (out (next true)) (out true)) =
        some (out (next true)) from rfl)).join

theorem tagEq {x y : Bool} (h : Join (out x) (out y)) : x = y := by
  have e := (Yuta.Admission.Many.meetIntro h).2.1
  cases x <;> cases y <;> simp_all

def Stable (q : Nat → Bool) := ∀ i j, q i = q j → q (i+1) = q (j+1)

/-- Three observations determine the whole table when the answer is stable. -/
def compileBit (q : Nat → Bool) :=
  foldBit (q 0) (fun v => if v = q 0 then q 1 else q 2)

theorem compileLaw (q : Nat → Bool) (stable : Stable q) (n : Nat) :
    Join (compileBit q (num n)) (out (q n)) := by
  let t := fun v => if v = q 0 then q 1 else q 2
  have next (i : Nat) : t (q i) = q (i+1) := by
    unfold t
    split
    · next h => exact stable 0 i h.symm
    · next h =>
      have diff : q 0 ≠ q 1 := by
        intro same
        apply h
        clear h
        induction i with
        | zero => rfl
        | succ i ih => exact (stable i 0 ih).trans same.symm
      apply stable 1 i
      cases e0 : q 0 <;> cases e1 : q 1 <;> cases ei : q i <;> simp_all
  have eq (i) : iterate (q 0) t i = q i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate,ih,next]
  exact (foldLaw (q 0) t n).trans (by rw [eq];exact .refl _)

theorem oneBit_iff (p : Expr → Expr) (q : Nat → Bool)
    (law : ∀ n, Join (p (num n)) (out (q n))) :
    (∃ start next, ∀ n, Join (foldBit start next (num n)) (p (num n))) ↔ Stable q := by
  constructor
  · rintro ⟨s,t,h⟩ i j eq
    have same (n) := tagEq ((foldLaw s t n).symm.trans ((h n).trans (law n)))
    rw [← same i,← same j] at eq
    rw [← same (i+1),← same (j+1),iterate,iterate,eq]
  · intro stable
    exact ⟨q 0,(fun v => if v = q 0 then q 1 else q 2),
      fun n => (compileLaw q stable n).trans (law n).symm⟩

theorem threshold_gap : ¬ ∃ start next, ∀ n,
    Join (foldBit start next (num n)) (ask 1 (num n)) := by
  have law (n) : Join (ask 1 (num n)) (out (decide (1 < n))) := by
    by_cases h : 1 < n <;> simpa [out,h] using askLaw 1 n
  intro yes
  have bad := (oneBit_iff _ _ law).mp yes 0 1 rfl
  cases bad

open Yuta.Foundation
def advance (n : Nat) (_ : Unit) := some (n+1)
abbrev machine (q : Nat → Bool) := History.model q advance

theorem history (q : Nat → Bool) (n : Nat) (xs : List Unit) :
    History.ask q advance n xs = some (q (n + xs.length)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    change History.ask q advance (n+1) xs = _
    rw [ih,List.length_cons,show n+1+xs.length = n+(xs.length+1) by omega]

theorem future (q : Nat → Bool) (i j : Nat) :
    save (machine q) i = save (machine q) j ↔ ∀ a, q (i+a) = q (j+a) := by
  rw [History.test]
  constructor
  · intro h a
    simpa only [history,List.length_replicate,Option.some.injEq] using h (List.replicate a ())
  · intro h xs
    rw [history,history,h]

def threshold (i n : Nat) := decide (i < n)

theorem thresholdStates (i n m : Nat) :
    save (machine (threshold i)) n = save (machine (threshold i)) m ↔
      min n (i+1) = min m (i+1) := by
  rw [future]
  simp only [threshold,decide_eq_decide]
  constructor
  · intro h
    have hn := h (i-n)
    have hm := h (i-m)
    omega
  · intro h a
    omega

theorem lowerBound (i : Nat) {C : Type} (code : Nat → C) (r : System C Unit Bool)
    (ok : Exact (machine (threshold i)) code r) :
    Function.Injective (fun j : Fin (i+2) => code j.val) := by
  intro j l eq
  have h := (thresholdStates i j l).mp (lower _ ok eq)
  exact Fin.ext (by omega)

def cap (i n : Nat) : Fin (i+2) := ⟨min n (i+1),by omega⟩

def counter (i : Nat) : System (Fin (i+2)) Unit Bool :=
  History.model (fun j => threshold i j.val) (fun j _ => some (cap i (j.val+1)))

theorem upperBound (i : Nat) : Exact (machine (threshold i)) (cap i) (counter i) where
  now n := by
    change decide (i < min n (i+1)) = decide (i < n)
    simp only [decide_eq_decide]
    omega
  next n a c := by
    change some (cap i ((cap i n).val+1)) = some c ↔ ∃ y, some (n+1) = some y ∧ cap i y = c
    have eq : cap i ((cap i n).val+1) = cap i (n+1) := Fin.ext (by simp only [cap]; omega)
    simp [eq]

theorem state_iff (q : Nat → Bool) :
    Stable q ↔ ∀ n m, q n = q m → save (machine q) n = save (machine q) m := by
  constructor
  · intro stable n m same
    rw [future]
    intro a
    induction a with
    | zero => exact same
    | succ a ih => exact stable _ _ ih
  · intro h n m same
    exact (future q n m).mp (h n m same) 1

/-- Relative completeness for any class of programs, including all accepted
linear terms. Only total Boolean observations on numerals are compared. -/
theorem complete_iff (allow : Expr → Prop) :
    (∀ p, allow p → ∀ q : Nat → Bool, (∀ n, Join (.app p (num n)) (out (q n))) →
      ∃ s t, ∀ n, Join (foldBit s t (num n)) (.app p (num n))) ↔
    (∀ p, allow p → ∀ q : Nat → Bool, (∀ n, Join (.app p (num n)) (out (q n))) →
      ∀ n m, q n = q m → save (machine q) n = save (machine q) m) := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro law
  exact (oneBit_iff _ _ law).trans (state_iff q)

/-- Check every Boolean transition table and seed, plus the composed
threshold probe that cannot be represented by any of these eight folds. -/
def bitChecks : Option Bool := do
  let d ← (default : Surface.Kernel).push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let d ← d.push (.data "N" false false shapeN none)
  let accepted := fun (op : Expr → Expr) =>
    (d.compileCall (.lam .once linear N (op (.var 0))) (.pi .once linear N bit)).isSome
  let bs := [false,true]
  return accepted (ask 1) && bs.all fun s => bs.all fun l => bs.all fun r =>
    accepted (foldBit s (fun z => if z then r else l))

#guard bitChecks == some true

#print axioms complete_iff
#print axioms compileLaw
#print axioms layer_iff
#print axioms universal_iff
#print axioms pairwise
#print axioms oneBit_iff
#print axioms threshold_gap
#print axioms state_iff
#print axioms lowerBound
#print axioms upperBound

end Complete

end FamilyElimination
