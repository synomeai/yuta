import Yuta.Kernel.Realization
import Yuta.Kernel.Declarations

/-! What a term may consume. A column keeps the types and bodies of its
constants with every older body unfolded. A term is written with the names, is
typed with the bodies in their places (`Column.view`), and pays for the names.
The rules are those of `Yuta.Typing.Allow`. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Grant Fits Calls)
open Yuta.Decision.Total (Rule yields reject found StableForm ChildRules actual)

/-- May values of this normal type be copied? `free i` says so for a type
variable. A family answers for its parameters, a constant for itself. -/
def copies (d : Sig) (free : Nat → Bool) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .var i => free i
  | .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then copies d free xs[i] else false
    | none => false
  | .sigma b c a e => (b == .index || copies d free a) &&
      (c == .index || copies d (fun i => i != 0 && free (i-1)) e)
  | t => claimed d 0 t
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

/-- A type reduces to its stable form. The judgment determines which names are in scope. -/
def Normal (J : Ctx → Expr → Expr → Prop) (g : Ctx) (a : Expr) : Rule Expr := fun n =>
  FormedFor J g ∧ HasSort (J g) a ∧ Star a n ∧ StableForm n

/-- A term has a stable type. This does not require reducing the term. -/
def Head (J : Ctx → Expr → Expr → Prop) (g : Ctx) (t : Expr) : Rule Expr := fun n =>
  FormedFor J g ∧ J g t n ∧ StableForm n

/-- Only repeated use needs a stable, typed witness for the chosen copy predicate. -/
def MayShare (J : Ctx → Expr → Expr → Prop) (copy : Expr → Prop) (g : Ctx) (b : Binder) :=
  if b.mode.logical == .many then ∃ n, Normal J g b.ty n ∧ copy n else True

theorem MayShare.evidence {J copy g b} (h : MayShare J copy g b) :
    Yuta.Decision.Total.SharingEvidence copy b := by
  intro many
  obtain ⟨n,⟨_,_,r,s⟩,c⟩ := (show ∃ n, Normal J g b.ty n ∧ copy n by
    simpa only [MayShare,many,BEq.rfl,ite_true] using h)
  exact ⟨n,r,s,c⟩

/-- A constant of the column. `body` is absent for a hole. -/
structure Slot extends Const where
  body : Option Expr := none
  deriving BEq

/-- `sig` has the families and the holes; `slots` has all constants. -/
structure Column where
  sig : Sig := {}
  slots : List Slot := []

def Column.slot? (c : Column) (k : String) : Option Slot := c.slots.find? (·.name == k)

/-- Every visible body in its place. -/
def Column.view (c : Column) : SigMap := {glob := fun k => ((c.slot? k).bind Slot.body).getD (.global k)}

/-- The constants stand below the local variables. -/
def resources (d : Column) (g : Ctx) : Ctx := g ++ d.slots.map (·.binding)

def LambdaOK (frame : Ctx) (live : Bool) (k : Calls) (b : Grant) (u : Uses) :=
  live = true → Fits b (u 0) ∧ (k = .many → Capture frame (tail u))

def arms (n : Nat) (k : String) (ps : List Expr) (m : Expr) (live : Bool) :
    List (Row × Nat) → Routes → (xs : List Expr) → ChildRules xs → Rule BranchPlans
  | [],[],[],_ => yields []
  | (r,_)::rs,bits::p,x::xs,go =>
    found (branchScope n k ps r bits m).toOption >>>= fun s =>
    go x (by simp) live >>>= fun u =>
    arms n k ps m live rs p xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun rest =>
    yields ((s.recursive,⟨.univ 0,u⟩)::rest)
  | _,_,_,_ => reject

theorem arms.each {n k ps m l rs p xs qs} {go : ChildRules xs} (q : arms n k ps m l rs p xs go qs) :
    ∀ x, ∀ h : x ∈ xs, ∃ v, go x h l v := by
  induction rs generalizing p xs qs with
  | nil => cases p <;> cases xs <;> first | exact False.elim q | simp
  | cons z rs ih =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try exact False.elim q
    rw [arms] at q
    obtain ⟨_,_,_,h,_,t,_⟩ := q
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,h⟩
    · exact ih t y mem

open Yuta.Admission
open Yuta.Decision.Total (fromSome)

/-- The declaration view supplies evidence, never a second traversal. -/
def Column.account (share : Ctx → Binder → Prop) (d : Column) : Named where
  sig := d.sig
  act := d.view.act
  lookup g k i := ∃ z, found (d.slots.zipIdx.find? (fun z => z.1.name == k)) z ∧ g.length + z.2 = i
  share := share
  closure := fun g => LambdaOK (resources d g)
  stable g a := Formed d.sig g ∧ StableForm a
  normal := Normal (Types d.sig)
  family g x := ∃ k ix, Head (Types d.sig) g x (.fam k ix)

/- Both checkers already have the placed domain A. Keep the children
suspended until their guards succeed, including the second guard for Σ. -/
section
open Yuta.Decision.Total (Via require thenR)
open Yuta.Decision.Total.Via
variable {β : Type} {den : β → Uses} {D : Accounting} {S : Scope}
  {live : Bool} {l : Nat}

@[inline] def Accounting.univR (empty : β) (zeroEq : den empty = Yuta.Metatheory.zero) :
    Via den fun z => Derivation Selected (.use D S live (.univ l) z) :=
  recast (done empty zeroEq) fun _ => ⟨by rintro rfl; exact .useUniv, fun h => by cases h; rfl⟩

variable {b : Grant} {a e A B : Expr} {k : Calls} {c : Grant}
  (eq : A = D.act S a) (ask : Decidable (D.asks S.ctx ⟨b,A⟩))
  (dom : ∀ l, Via den fun u => Derivation Selected (.use D S l a u))
  (body : ∀ l, Via den fun v => Derivation Selected (.use D (D.bind S ⟨b,A⟩) l e v))
  (empty : β) (zeroEq : den empty = Yuta.Metatheory.zero)

@[inline] def Accounting.piR :
    Via den fun z => Derivation Selected (.use D S live (.pi k b a e) z) :=
  recast (Via.under ask fun _ =>
    seqWith (q := Function.const Uses _) (dom false) fun _ _ =>
    seqWith (q := Function.const Uses _) (body false) fun _ _ => done empty zeroEq) (by
    subst eq
    intro z; simp only [Function.const, require, thenR, iff_def, and_imp, exists_imp]
    constructor
    · intros; subst z; constructor <;> assumption
    · intro h; cases h; solve_by_elim (maxDepth := 12) [Exists.intro, And.intro])

@[inline] def Accounting.sigmaR
    (eq' : B = D.act (D.bind S ⟨b,A⟩) e)
    (second : Unit → Decidable (D.asks (⟨b,A⟩::S.ctx) ⟨c,B⟩)) :
    Via den fun z => Derivation Selected (.use D S live (.sigma b c a e) z) :=
  recast (Via.under ask fun _ => Via.under (second ()) fun _ =>
    seqWith (q := Function.const Uses _) (dom false) fun _ _ =>
    seqWith (q := Function.const Uses _) (body false) fun _ _ => done empty zeroEq) (by
    subst eq'; subst eq
    intro z; simp only [Function.const, require, thenR, iff_def, and_imp, exists_imp]
    constructor
    · intros; subst z; constructor <;> assumption
    · intro h; cases h; solve_by_elim (maxDepth := 12) [Exists.intro, And.intro])

@[inline] def Accounting.lamR
    (close : ∀ v, Decidable (D.closure live S k b (den v)))
    (drop : β → β) (dropEq : ∀ v, den (drop v) = tail (den v)) :
    Via den fun z => Derivation Selected (.use D S live (.lam k b a e) z) :=
  recast (Via.under ask fun _ =>
    seqWith (q := Function.const Uses _) (dom false) fun _ _ =>
    seqWith (body live) (q := fun v => require (D.closure live S k b v) (yields (tail v)))
      fun v _ => Via.under (close v) fun _ => done (drop v) (dropEq v)) (by
    subst eq
    intro z; simp only [Function.const, require, thenR, yields, iff_def, and_imp, exists_imp]
    constructor
    · intros; subst z; constructor <;> assumption
    · intro h; cases h; solve_by_elim (maxDepth := 12) [Exists.intro, And.intro])

end

section
open Yuta.Decision.Total (Via thenR require)
open Yuta.Decision.Total.Via
variable {β : Type} {den : β → Uses} {D : Accounting} {S : Scope}
  {live : Bool} {b c : Grant} {A B : Expr} {k : Calls}

/- The type checker has already exposed the head. Only the modes have
to agree with a second derivation, not the representatives of the types. -/
variable {f x y s : Expr} (op : Demand β)
  (arg : ∀ l, Via den fun v => Derivation Selected (.use D S l x v))
  (give : Unit → Decidable (D.gives S b x))

@[inline] def Accounting.appR
    (fnUse : ∀ l, Via den fun u => Derivation Selected (.use D S l f u))
    (reg : D.regular f (.pi k b A B) S)
    (fn : Types D.sig S.ctx (D.act S f) (.pi k b A B))
    (law : ∀ u v, den (op.app b u v) = Demand.logical.app b (den u) (den v)) :
    Via den fun z => Derivation Selected (.use D S live (.app f x) z) :=
  recast (seqWith (fnUse live)
    (q := fun u => thenR _ fun v => require _ (yields (Demand.logical.app b u v))) fun u _ =>
    seqWith (arg (Demand.input live b)) fun v _ =>
    Via.under (give ()) fun _ => done (op.app b u v) (law u v)) fun z => by
    constructor
    · rintro ⟨_,p,_,q,g,rfl⟩
      exact .useApp reg fn p q g
    · intro h
      cases h with
      | useRedex => cases reg
      | useApp _ other p q g =>
        cases (typeUnique fn other).pi.2.1
        exact ⟨_,p,_,q,g,rfl⟩

@[inline] def Accounting.packR (shape : D.pair S s (.sigma b c A B))
    (join : ∀ {t}, D.pair S s t → Join (D.act S s) t)
    (ann : ∀ l, Via den fun w => Derivation Selected (.use D S l s w))
    (right : ∀ l, Via den fun v => Derivation Selected (.use D S l y v))
    (give' : Unit → Decidable (D.gives S c y))
    (law : ∀ u v, den (op.pack b c u v) = Demand.logical.pack b c (den u) (den v)) :
    Via den fun z => Derivation Selected (.use D S live (.pack s x y) z) :=
  recast (seqWith (q := Function.const Uses _) (ann false) fun _ _ =>
    seqWith (arg (Demand.input live b))
      (q := fun u => thenR _ fun v => require _ (require _ (yields (Demand.logical.pack b c u v))))
      fun u _ =>
    seqWith (right (Demand.input live c)) fun v _ =>
    Via.under (give ()) fun _ => Via.under (give' ()) fun _ =>
    done (op.pack b c u v) (law u v)) fun z => by
    constructor
    · rintro ⟨_,p,_,q,_,r,g,g',rfl⟩
      exact .usePack shape p q r g g'
    · intro h
      cases h with
      | usePack other p q r g g' =>
        obtain ⟨rfl,rfl,_,_⟩ := ((join shape).symm.trans (join other)).sigma
        exact ⟨_,p,_,q,_,r,g,g',rfl⟩
end

abbrev Column.admit (share : Ctx → Binder → Prop) (d : Column) (g : Ctx) (live : Bool) (t : Expr) : Rule Uses :=
  fun u => Derivation Selected (.use (.named (Column.account share d)) {ctx := g} live t u)

abbrev Allow (d : Column) := Column.admit (MayShare (Types d.sig) (Yuta.Typing.copies d.sig (fun _ => false) · = true)) d

section
variable {share : Ctx → Binder → Prop} {d : Column} {g : Ctx} {live : Bool}

theorem Column.pass_iff {ms xs u} :
    Derivation Selected (.pass (.named (Column.account share d)) {ctx := g} live ms xs u) ↔
      actual live ms xs (fun x _ b => Column.admit share d g b x) u := by
  induction ms generalizing xs u with
  | nil =>
    cases xs <;> simp only [actual]
    · exact ⟨fun h => by cases h; rfl, by rintro rfl; exact .useNil⟩
    · exact ⟨(fun h => by cases h),fun h => by contradiction⟩
  | cons b ms ih =>
    cases xs <;> simp only [actual]
    · exact ⟨(fun h => by cases h),fun h => by contradiction⟩
    constructor
    · intro h; cases h with
      | useCons p _ q => exact ⟨_,p,_,ih.mp q,rfl⟩
    · rintro ⟨_,p,_,q,rfl⟩
      exact .useCons p trivial (ih.mpr q)

abbrev Column.plans (ps : Bills) : BranchPlans := ps.map fun p => (p.1,⟨.univ 0,p.2⟩)

theorem Column.bills_iff {n k qs m rs p bs ys}
    (lp : List.length p = List.length rs) (lb : List.length bs = rs.length) :
    arms n k qs m live rs p bs (fun x _ b => Column.admit share d g b x) ys ↔
      ∃ ps, Derivation Selected (.bills (.named (Column.account share d)) {ctx := g}
        live n k (rs.zip (p.zip bs)) ps) ∧ Column.plans ps = ys := by
  induction rs generalizing p bs ys with
  | nil =>
    cases p <;> cases bs <;> simp at lp lb
    rw [arms]
    constructor
    · exact fun h => ⟨[],.useEmpty,h⟩
    · rintro ⟨_,h,rfl⟩; cases h; rfl
  | cons a rs ih =>
    cases p <;> cases bs <;> simp at lp lb
    rcases a with ⟨r,i⟩
    rw [arms]
    constructor
    · rintro ⟨b,s,_,child,_,tail,e⟩
      obtain ⟨_,q,rfl⟩ := (ih lp lb).mp tail
      exact ⟨_,.useBranch (fromSome s) child q,e⟩
    · rintro ⟨_,h,rfl⟩
      cases h with
      | useBranch sc child tail =>
        obtain ⟨b',s,e⟩ := scopeTransport (qs' := qs) (m' := m) sc
        exact ⟨b',by rw [s]; rfl,_,child,_,(ih lp lb).mpr ⟨_,tail,rfl⟩,by simp [yields,Column.plans,e]⟩
end

end Yuta.Typing
