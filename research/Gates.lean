import Candidate.Projection
import research.Pi

/-! Pre-checker experiments. None of these observations adds a rule to Has. -/
namespace Yuta.Pilot.Gates
open Expr Examples

-- P1. Keep the asymmetry as a regression case.
def wrapped := app (lam idx U (.var 0)) n
theorem typedWrapped : Accept [] wrapped U := by
  have ok : Allowed [] idx U (.type 1) :=
    ⟨.inl rfl,fun _ _ => .sort,by intro h; contradiction⟩
  have f : Has [] (lam idx U (.var 0)) (pi .unrestricted idx U U) [] :=
    Has.lam .sort ok .sort (Has.var .here) (fun _ => rfl)
  exact ⟨.nil,[],Has.app f .nat (fun _ => rfl) (empty rfl),.refl _⟩

inductive Raw : Ctx → Cap → Expr → Prop where
  | nat : Raw g c (.const "Nat")
  | sort : Raw g .share (.sort u)
  | fn : Raw g .share (.pi .unrestricted b a t)
  | result : Raw ((b,a)::g) .value t → Raw g .value (.pi k b a t)
  | param : Slot g i b a → asks b c → Raw g c (.var i)
  | family : Raw ((b,a)::g) c t → Raw g c (.lam b a t)
  | atIndex : Raw g c f → Raw g c (.app f x)

theorem rawMismatch (k : Cap) : Raw [] k n ∧ ¬ Raw [] k wrapped := by
  refine ⟨.nat,fun h => ?_⟩
  cases h with
  | atIndex f =>
    cases f with
    | family body =>
      cases body with
      | param s w => cases s; cases k <;> contradiction

-- Finite evidence only. No claim that a normal form always exists.
inductive Root : Expr → Expr → Prop where
  | beta : Root (.app (.lam b a e) x) (instantiate e x)

inductive Reach : Expr → Expr → Prop where
  | refl : Reach a a
  | step : Root a x → Reach x y → Reach a y

section
variable {g : Ctx} {e a t x y : Expr} {b : Binder} {d : Bag} {c : Cap}
def Seen (g : Ctx) (c : Cap) (a : Expr) := ∃ z, Reach a z ∧ Fact g c z

theorem invariant (q : Has g a t d) (s : Root a x) :
    Seen g c a ↔ Seen g c x := by
  constructor
  · rintro ⟨z,r,f⟩
    cases r with
    | refl => cases s; exact ⟨_,.refl,f.beta q⟩
    | step h tail => cases s; cases h; exact ⟨_,tail,f⟩
  · rintro ⟨z,r,f⟩
    exact ⟨_,.step s r,f⟩

theorem invariant_chain (q : Has g a t d) (r : Reach a x) :
    Seen g c a ↔ Seen g c x := by
  induction r with
  | refl => rfl
  | step s _ ih =>
    apply (invariant q s).trans
    cases s
    exact ih (preserve q)

theorem substReach (r : Reach a x) (σ : Sub) : Reach (subst σ a) (subst σ x) := by
  induction r with
  | refl => exact .refl
  | step s _ ih =>
    cases s
    rw [subst_instantiate] at ih
    exact .step .beta ih

theorem substSeen (v : Seen g c a) (p : SubOK g h σ m) : Seen h c (subst σ a) := by
  obtain ⟨z,r,f⟩ := v
  exact ⟨_,substReach r σ,f.sub p⟩

theorem repaired (k : Cap) : Seen [] k wrapped := ⟨n,.step .beta .refl,.nat⟩

-- A root-only strategy misses a redex in the codomain.
theorem underPiTyped : Accept [] (.pi .unrestricted live n wrapped) U := by
  have ok : Allowed [(live,n)] idx U (.type 1) :=
    ⟨.inl rfl,fun _ _ => .sort,by intro h; contradiction⟩
  have f : Has [(live,n)] (lam idx U (.var 0)) (pi .unrestricted idx U U) [] :=
    Has.lam .sort ok .sort (Has.var .here) (fun _ => rfl)
  have ret : Has [(live,n)] wrapped U [] :=
    Has.app f .nat (fun _ => rfl) (empty rfl)
  exact ⟨.nil,[],Has.pi .nat liveOK ret,.refl _⟩

theorem underPi : ¬ ∃ z, Reach (.pi .unrestricted live n wrapped) z ∧ Raw [] .value z := by
  rintro ⟨z,r,f⟩
  cases r with
  | step s _ => cases s
  | refl =>
    cases f with
    | result w =>
      cases w with
      | atIndex h =>
        cases h with
        | family body =>
          cases body with
          | param s w => cases s; contradiction

-- P2. For data, binder admissibility repackages two independent bits.
def useAs (g : Ctx) (a : Expr) (p : Phase) (k : Usage) :=
  Allowed g ⟨p,k,{}⟩ a (.type 0)

theorem axes (p : Phase) (k : Usage) :
    useAs g a p k ↔
      (p = .exist → Fact g .value a) ∧ (k = .unrestricted → Fact g .share a) := by
  constructor
  · exact fun h => ⟨fun hp => (h.repr hp).2,fun hk => h.copy hk (by decide)⟩
  · exact fun h => ⟨.inl rfl,fun hk _ => h.2 hk,fun hp => ⟨by decide,h.1 hp⟩⟩

theorem independent : (Fact [] .value once ∧ ¬ Fact [] .share once) ∧
    (Fact [] .share (.sort .prop) ∧ ¬ Fact [] .value (.sort .prop)) := by
  exact ⟨⟨.result .nat,fun h => by cases h⟩,⟨.sort,fun h => by cases h⟩⟩

-- P3. Reconstruct a result type, never accept a term with this function.
-- Only lambda nodes contribute payload. Pi domains/codomains each need hints.
inductive Hints where
  | leaf
  | pair (l r : Hints)
  | call (k : Usage) (body : Hints)

def lookup : Ctx → Nat → Option Expr
  | [], _ => none
  | (_,a) :: _, 0 => some (rename Nat.succ a)
  | _ :: g, i+1 => (lookup g i).map (rename Nat.succ)

theorem slotLookup (q : Slot g i b a) : lookup g i = some a := by
  induction q <;> simp [lookup, *]

def candidate (g : Ctx) : Expr → Hints → Option Expr
  | .sort u, .leaf => some (.sort (next u))
  | .const "Nat", .leaf => some U
  | .var i, .leaf => lookup g i
  | .pi _ b a t, .pair l r => do
    let .sort u ← candidate g a l | none
    let .sort v ← candidate ((b,a)::g) t r | none
    return .sort (product u v)
  | .sigma b _ a t, .pair l r => do
    let .sort u ← candidate g a l | none
    let .sort v ← candidate ((b,a)::g) t r | none
    return .sort (sumSort u v)
  | .pair ann _ _, .leaf => some ann
  | .unpack x e, .pair l r => do
    let .sigma b s a t ← candidate g x l | none
    return rename (fun i => i - 2) (← candidate ((s,t)::(b,a)::g) e r)
  | .lam b a e, .call k h => do
    return .pi k b a (← candidate ((b,a)::g) e h)
  | .app f v, .pair l _ => do
    let .pi _ _ _ t ← candidate g f l | none
    return instantiate t v
  | _, _ => none

theorem recover (q : Has g e a d) : ∃ h, candidate g e h = some a := by
  induction q with
  | sort | nat => exact ⟨.leaf,rfl⟩
  | var v => exact ⟨.leaf,slotLookup v⟩
  | pi _ _ _ l r =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := r
    exact ⟨.pair i j,by simp [candidate,hi,hj]⟩
  | sigma _ _ _ _ l r =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := r
    exact ⟨.pair i j,by simp [candidate,hi,hj]⟩
  | pair => exact ⟨.leaf,rfl⟩
  | unpack _ _ _ ix _ ie =>
    obtain ⟨i,hi⟩ := ix
    obtain ⟨j,hj⟩ := ie
    exact ⟨.pair i j,by simp [candidate,hi,hj,lowerTwo]⟩
  | @lam _ _ _ _ _ _ _ _ k _ _ _ _ _ _ _ body =>
    obtain ⟨i,hi⟩ := body
    exact ⟨.call k i,by simp [candidate,hi]⟩
  | app _ _ _ _ l r =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,_⟩ := r
    exact ⟨.pair i j,by simp [candidate,hi]⟩
  | perm _ _ ih => exact ih

theorem ambiguous : Has [] ident many [] ∧ Has [] ident once [] :=
  ⟨identity,Has.lam .nat liveOK .nat (Has.var .here) (by intro h; contradiction)⟩

def nestedTerm := app (lam live many (lam live many (lam live many ident))) ident
def traceFor (k : Usage) := Hints.pair
  (.call .linear (.call k (.call k (.call .unrestricted .leaf))))
  (.call .unrestricted .leaf)
#guard candidate [] nestedTerm (traceFor .linear) == some result
#guard candidate [] nestedTerm (traceFor .unrestricted) != some result
-- A missing argument still yields a candidate, not a typing derivation.
#guard candidate [] (app ident (.var 42)) (.pair (.call .unrestricted .leaf) .leaf) == some n

end
-- P4. Structural projection given keep/drop decisions. A separate typing
-- pass MUST justify application decisions and check erased linear demands.
-- Runtime lambdas carry only a fixed dummy domain.
open Conversion
abbrev Links := Nat → Nat → Prop
inductive Keep (R : Links) : Nat → Nat → Prop where
  | here : Keep R 0 0
  | there : R i j → Keep R (i+1) (j+1)
inductive Drop (R : Links) : Nat → Nat → Prop where
  | there : R i j → Drop R (i+1) j

inductive Project : Links → Expr → Expr → Prop where
  | var : R i j → Project R (.var i) (.var j)
  | lam {b : Binder} : b.phase = Phase.exist → Project (Keep R) e t →
      Project R (.lam b a e) (.lam live n t)
  | ghost {b : Binder} : b.phase = Phase.erase → Project (Drop R) e t → Project R (.lam b a e) t
  | app : Project R f u → Project R x v → Project R (.app f x) (.app u v)
  | skip : Project R f u → Project R (.app f x) u

  | both : Project R x u → Project R y v → Project R (.pair a x y) (twoFields u v)
  | first : Project R x u → Project R (.pair a x y) (oneField u)
  | second : Project R y v → Project R (.pair a x y) (oneField v)
  | neither : Project R (.pair a x y) zeroFields
  | unpack : Project R x u → Project R (.lam b a (.lam s t e)) v →
      Project R (.unpack x e) (.app u v)

variable {e t x y : Expr}
variable {R S : Links} {ρ τ : Ren} {σ δ : Sub}

theorem renOne : rename ρ (oneField x) = oneField (rename ρ x) := by
  simp only [oneField,wrap,rename,rename_rename]; rfl
theorem renTwo : rename ρ (twoFields x y) = twoFields (rename ρ x) (rename ρ y) := by
  simp only [twoFields,wrap,rename,rename_rename]; rfl
theorem subOne : subst σ (oneField x) = oneField (subst σ x) := by
  simp only [oneField,wrap,subst,subst_rename,rename_subst]; rfl
theorem subTwo : subst σ (twoFields x y) = twoFields (subst σ x) (subst σ y) := by
  simp only [twoFields,wrap,subst,subst_rename,rename_subst]; rfl

theorem Project.ren (q : Project R e t)
    (p : ∀ i j, R i j → S (ρ i) (τ j)) :
    Project S (rename ρ e) (rename τ t) := by
  induction q generalizing S ρ τ with
  | var h => exact .var (p _ _ h)
  | lam h _ ih =>
    refine .lam h (ih (S := Keep S) (ρ := upRen ρ) (τ := upRen τ) ?_)
    intro i j l
    cases l with
    | here => exact .here
    | there w => exact .there (p _ _ w)
  | ghost h _ ih =>
    refine .ghost h (ih (S := Drop S) (ρ := upRen ρ) (τ := τ) ?_)
    intro i j l
    cases l with
    | there w => exact .there (p _ _ w)
  | app _ _ f v => exact .app (f p) (v p)
  | skip _ f => exact .skip (f p)
  | both _ _ l r =>
    rw [renTwo]
    exact .both (l p) (r p)
  | first _ l =>
    rw [renOne]
    exact .first (l p)
  | second _ r =>
    rw [renOne]
    exact .second (r p)
  | neither => exact .neither
  | unpack _ _ l r => exact .unpack (l p) (r p)

theorem Project.sub (q : Project R e t)
    (p : ∀ i j, R i j → Project S (σ i) (δ j)) :
    Project S (subst σ e) (subst δ t) := by
  induction q generalizing S σ δ with
  | var h => exact p _ _ h
  | lam h _ ih =>
    refine .lam h (ih (S := Keep S) (σ := upSub σ) (δ := upSub δ) ?_)
    intro i j l
    cases l with
    | here => exact .var .here
    | there w => exact (p _ _ w).ren (ρ := Nat.succ) (τ := Nat.succ) (fun _ _ v => .there v)
  | ghost h _ ih =>
    refine .ghost h (ih (S := Drop S) (σ := upSub σ) (δ := δ) ?_)
    intro i j l
    cases l with
    | there w =>
      have r := (p _ _ w).ren (S := Drop S) (ρ := Nat.succ) (τ := id) (fun _ _ v => .there v)
      rw [rename_id] at r
      exact r
  | app _ _ f v => exact .app (f p) (v p)
  | skip _ f => exact .skip (f p)
  | both _ _ l r =>
    rw [subTwo]
    exact .both (l p) (r p)
  | first _ l =>
    rw [subOne]
    exact .first (l p)
  | second _ r =>
    rw [subOne]
    exact .second (r p)
  | neither => exact .neither
  | unpack _ _ l r => exact .unpack (l p) (r p)

theorem liveSub (body : Project (Keep R) e t) (arg : Project R x y) :
    Project R (instantiate e x) (instantiate t y) := by
  apply Project.sub body
  intro i j l
  cases l with
  | here => exact arg
  | there w => exact .var w

theorem ghostSub (body : Project (Drop R) e t) (x : Expr) :
    Project R (instantiate e x) t := by
  have q := body.sub (S := R) (σ := single x) (δ := Expr.var) (by
    intro i j l
    cases l with
    | there w => exact .var w)
  rw [subst_id] at q
  exact q

theorem noGhostRead : ¬ Project R (.lam ghost n (.var 0)) t := by
  intro q
  cases q with
  | lam w => contradiction
  | ghost _ h => cases h with
    | var l => cases l

-- Without the function's checked binder an application is ambiguous.
theorem ambiguousProjection :
    Project Eq (app (.var 0) (.var 1)) (.var 0) ∧
    Project Eq (app (.var 0) (.var 1)) (app (.var 0) (.var 1)) :=
  ⟨.skip (.var rfl),.app (.var rfl) (.var rfl)⟩

-- The only live linear argument is passed to an erased binder.
def forgetLive := app (lam ghost n (.var 0)) (.var 0)
theorem logicalOnly : Accept resource forgetLive n := by
  have ok : Allowed resource ghost n (.type 0) :=
    ⟨.inl rfl,by intro h; contradiction,by intro h; contradiction⟩
  have f : Has resource (lam ghost n (.var 0)) (.pi .unrestricted ghost n n) [] :=
    Has.lam .nat ok .nat (Has.var .here) (fun _ => rfl)
  have v : Has resource (.var 0) n [0] := Has.var .here
  exact ⟨.bind .nil .nat linOK,[0],Has.app f v (by intro h; contradiction) (empty rfl),.refl _⟩

theorem notRunnable : ¬ Project Eq forgetLive t := by
  intro q
  cases q with
  | app h _ => exact noGhostRead h
  | skip h => exact noGhostRead h

-- Rechecking only the reduct would miss the original erasure violation.
theorem afterLogical : Accept resource (.var 0) n ∧ Project Eq (.var 0) (.var 0) :=
  ⟨accepted_beta logicalOnly,.var rfl⟩

-- P5. A tiny public interface model. Only already validated declarations
-- may be exported. Names stand for resolved, stable declaration identities.
inductive Entry where
  | opaqueTy (req : Requirement)
  | exposed (body : Expr)

structure Module where
  api : String → Option Entry
  privateBody : String → Option Expr

-- None denotes an inconclusive observation, never a negative guarantee.
-- Closed aliases and selected Pi shapes only. Not a conversion algorithm.
def observe (api : String → Option Entry) (c : Cap) : Nat → Expr → Option Bool
  | 0, _ => none
  | _+1, .const "Nat" => some true
  | k+1, .const name => do
    match ← api name with
    | .exposed body => observe api c k body
    | .opaqueTy r => some (match c with | .value => r.value | .share => r.share)
  | _+1, .sort _ => some (match c with | .value => false | .share => true)
  | k+1, .pi calls _ _ t =>
    match c with
    | .share => some (calls == .unrestricted)
    | .value => observe api .value k t
  | k+1, .app (.lam _ _ body) x => observe api c k (instantiate body x)
  | _, _ => none

theorem privateChange (m m' : Module) (same : m.api = m'.api) :
    observe m.api = observe m'.api := congrArg observe same

def exports : String → Option Entry
  | "Buffer" => some (.opaqueTy ⟨true,false⟩)
  | "Alias" => some (.exposed wrapped)
  | _ => none

def old : Module := ⟨exports,fun _ => some n⟩
def new : Module := ⟨exports,fun _ => some once⟩
#guard old.privateBody "Buffer" != new.privateBody "Buffer"
#guard observe old.api .share 4 (.const "Buffer") == some false
#guard observe new.api .share 4 (.const "Buffer") == some false
#guard observe new.api .value 4 (.const "Buffer") == some true
#guard observe exports .share 4 (.const "Alias") == some true
#guard observe exports .value 4 (.pi .unrestricted live n wrapped) == some true
#guard observe exports .value 1 wrapped == none
#guard observe exports .value 4 (.const "Missing") == none
#guard observe (fun _ => some (.exposed (.const "Loop"))) .value 4 (.const "Loop") == none
#guard observe exports .share 4 (.const "Alias") !=
       observe (fun _ => some (.exposed once)) .share 4 (.const "Alias")

end Yuta.Pilot.Gates
