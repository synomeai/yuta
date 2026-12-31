import Yuta.Kernel.Reduction

/-! A single inductive family for typing and linear usage. The two
judgments have different subjects: typing sees visible definitions
unfolded, whereas usage pays for each written name. -/

namespace Yuta.Metatheory
open Yuta.Term

abbrev Cases := List ((Row × Nat) × List Bool × Expr)

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-- `n` binders that nobody uses. A motive and a branch are handed the
parameters again, and what they do may not depend on that copy. -/
inductive Idle : Nat → Expr → Prop where
  | zero : Idle 0 t
  | succ : Idle n t → Idle (n+1) (.lam k b a (lift 1 t))

end Yuta.Typing

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Mode Q D rank Fits)

def zero : Uses := fun _ => 0
def plus (u v : Uses) : Uses := fun i => u i + v i
def times (a : D) (u : Uses) : Uses := fun i => a * u i
def delta (i : Nat) : Uses := fun j => if i == j then 1 else 0
def tail (u : Uses) : Uses := fun i => u (i+1)

/-- The arms of one elimination with what each uses. -/
abbrev Bills := List (List Mode × Uses)

def Capture (frame : Ctx) (u : Uses) :=
  ∀ i b, frame[i]? = some b → b.mode.weight.get 0 = .many ∨ (u i).get 0 = 0

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory
open YutaUsage (Fits)

def Budget (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → Fits b.mode (u i)

/-- Uses that may be made any number of times. -/
def Reusable (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → (u i).get 0 ≠ 0 →
  b.mode.weight.get 0 = .many ∧ Fits b.mode (u i)

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Mode Fits Calls)

/-- What is known of the variables under a binder. -/
def under (m : Mode) (free : Nat → Bool) : Nat → Bool
  | 0 => m == .copied
  | i+1 => free i

/-- May values of this type be copied? A term that gives types answers
for the types that it gives. `free i` says that variable `i` is marked. -/
def copies (d : Sig) (free : Nat → Bool) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .var i => free i
  | .app f _ => copies d free f
  | .lam _ _ _ t => copies d (under .index free) t
  | .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then copies d free xs[i] else false
    | none => false
  | .sigma b c a e => (!b.consumes || copies d free a) && (!c.consumes || copies d (under b free) e)
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

def Copyable (d : Sig) (free : Nat → Bool) (a : Expr) := ∃ n, Star a n ∧ copies d free n = true

/-- The declared families, and which of their parameters must be marked. -/
structure Fams where
  sig : Sig
  need : String → List Nat := fun _ => []

/-- A child is a value, never a type, so its mode is never the mark. -/
def Plain (d : Sig) := ∀ k f, d.find k = some f → ∀ r ∈ f.shape.rows, ∀ m ix, Field.child m ix ∈ r.fields → m ≠ .copied

def marks (g : Ctx) : Nat → Bool := fun i => match g[i]? with
  | some b => b.mode == .copied
  | none => false

/-- A binder that lets a value be used many times. -/
def Asks (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true → Copyable d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def Gives (d : Sig) (g : Ctx) (m : Mode) (x : Expr) : Prop := m = .copied → Copyable d (marks g) x

def Filled (d : Sig) (g : Ctx) (need : List Nat) (xs : List Expr) : Prop :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copyable d (marks g) x

mutual
/-- The term with `s` for its variables and every visible body in its place. -/
def place (s : Sub) : Expr → Expr
  | .var i => s i
  | .global k => .global k
  | .univ l => .univ l
  | .pi k b a e => .pi k b (place s a) (place (up s) e)
  | .lam k b a e => .lam k b (place s a) (place (up s) e)
  | .sigma b c a e => .sigma b c (place s a) (place (up s) e)
  | .app (.lam _ _ _ e) x => place (Sub.put s (place s x)) e
  | .app f x => .app (place s f) (place s x)
  | .pack a x y => .pack (place s a) (place s x) (place s y)
  | .split x m t => .split (place s x) (place (up s) m) (place (up (up s)) t)
  | .fam k xs => .fam k (placeAll s xs)
  | .intro k j xs => .intro k j (placeAll s xs)
  | .elim k p m bs x => .elim k p (place s m) (placeAll s bs) (place s x)
def placeAll (s : Sub) : List Expr → List Expr
  | [] => []
  | x::xs => place s x::placeAll s xs
end

/-- `names` has a mode for every entry. `ctx` has the entries without a body, and
`sub` says what each name stands for there. -/
structure Scope where
  names : List Mode := []
  ctx : Ctx := []
  sub : Sub := .var

namespace Scope
def frame (S : Scope) : Ctx := S.names.map (⟨·,.univ 0⟩)
def at_ (S : Scope) (t : Expr) : Expr := place S.sub t
/-- An entry without a body. -/
def bind (S : Scope) (b : Binder) : Scope := ⟨b.mode::S.names,b::S.ctx,up S.sub⟩
/-- An entry with a body, given in its place. -/
def put (S : Scope) (m : Mode) (x : Expr) : Scope := ⟨m::S.names,S.ctx,Yuta.Metatheory.Sub.put S.sub x⟩
end Scope

/-- The least total for the branches of an `elim`. -/
def spent (ps : Bills) : Uses := charge (ps.map fun p => (p.1,⟨.univ 0,p.2⟩))

/-- Linear calculations common to a mathematical usage and its sparse
representation. No expression traversal or representation test. -/
structure Demand (α : Type) where
  add : α → α → α
  scale : YutaUsage.D → α → α
  drop : α → α
  arms : List (List Mode × α) → α

namespace Demand
variable {α : Type} (op : Demand α)

/-- A mode selects the premise before its result is scaled. Even when
the selected index is false the premise is required. -/
@[inline] abbrev input (live : Bool) (b : Mode) : Bool := live && b.consumes

/-- Discharge precisely the names introduced by each computation. -/
abbrev substitution (live : Bool) (b : Mode) (u : Uses) : Prop :=
  live = true → Fits b (u 0)

abbrev fields (live : Bool) (b c : Mode) (v : Uses) : Prop :=
  live = true → Fits b (v 1) ∧ Fits c (v 0)

abbrev closure (live : Bool) (S : Scope) (k : Calls) (b : Mode) (v : Uses) : Prop :=
  live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))

@[inline] abbrev argument (b : Mode) (x rest : α) := op.add (op.scale b.weight x) rest
@[inline] abbrev redex (b : Mode) (x body : α) := op.argument b x (op.drop body)
@[inline] abbrev app (b : Mode) (f x : α) := op.add f (op.scale b.weight x)
@[inline] abbrev pack (b c : Mode) (x y : α) := op.argument b x (op.scale c.weight y)
@[inline] abbrev split (x body : α) := op.add x (op.drop (op.drop body))
@[inline] abbrev elim (x : α) (ps : List (List Mode × α)) := op.add x (op.arms ps)

abbrev logical : Demand Uses := ⟨plus,times,tail,spent⟩
end Demand

def IsLambda : Expr → Bool | .lam .. => true | _ => false

end Yuta.Admission

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission
open YutaUsage (Mode Fits Calls)

/-- Raw typing inspects a placed term. Demand inspects the written term,
including the argument of a visible redex. Each can be queried separately. -/
inductive Claim where
  | tyAt (conversion : Bool) : Sig → Ctx → Expr → Expr → Claim
  | args : Sig → Ctx → List Expr → Ctx → List Expr → Claim
  | arms : Sig → Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Claim
  | use : Fams → Scope → Bool → Expr → Uses → Claim
  | pass : Fams → Scope → Bool → List Mode → List Expr → Uses → Claim
  | bills : Fams → Scope → Bool → Nat → String → Cases → Bills → Claim

/-- Only the final rule is restricted. The premises of a syntax rule
always allow conversion, even for a conversion-free conclusion. -/
abbrev Claim.ty := Claim.tyAt true

/-- The raw relations must also cover inputs for which the other
projection has no witness. Keep the two conclusions adjacent. -/
inductive Derivation : Claim → Prop where
  | var {d : Sig} : g[i]? = some b → Derivation (.tyAt conversion d g (.var i) (lift (i+1) b.ty))
  | useVar {D : Fams} : i < S.names.length → Derivation (.use D S live (.var i) (delta i))
  | univ {d : Sig} : Derivation (.tyAt conversion d g (.univ l) (.univ (l+1)))
  | useUniv {D : Fams} : Derivation (.use D S live (.univ l) zero)
  | pi {d : Sig} : Derivation (.ty d g a (.univ l)) → Derivation (.ty d (⟨b,a⟩::g) e (.univ r)) →
      Derivation (.tyAt conversion d g (.pi k b a e) (.univ (max l r)))
  | usePi {D : Fams} : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Derivation (.use D S false a u) →
      Derivation (.use D (S.bind ⟨b,S.at_ a⟩) false e v) → Derivation (.use D S live (.pi k b a e) zero)
  | sigma {d : Sig} : Derivation (.ty d g a (.univ l)) → Derivation (.ty d (⟨b,a⟩::g) e (.univ r)) →
      Derivation (.tyAt conversion d g (.sigma b c a e) (.univ (max l r)))
  | useSigma {D : Fams} : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Asks D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Derivation (.use D S false a u) → Derivation (.use D (S.bind ⟨b,S.at_ a⟩) false e v) →
      Derivation (.use D S live (.sigma b c a e) zero)
  | lam {d : Sig} : Derivation (.ty d g a (.univ l)) → Derivation (.ty d (⟨b,a⟩::g) e u) →
      Derivation (.tyAt conversion d g (.lam k b a e) (.pi k b a u))
  | useLam {D : Fams} : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Derivation (.use D S false a u) →
      Derivation (.use D (S.bind ⟨b,S.at_ a⟩) live e v) →
      (Demand.closure live S k b v) →
      Derivation (.use D S live (.lam k b a e) (tail v))
  | app {d : Sig} : Derivation (.ty d g f ty) → Join ty (.pi k b a e) → Derivation (.args d g [] [⟨b,a⟩] [x]) →
      Derivation (.tyAt conversion d g (.app f x) (Yuta.Term.subst [x] e))
  | useApp {D : Fams} : IsLambda f = false → Derivation (.ty D.sig S.ctx (S.at_ f) (.pi k b a e)) →
      Derivation (.use D S live f u) → Derivation (.use D S (Demand.input live b) x v) →
      Gives D.sig S.ctx b (S.at_ x) → Derivation (.use D S live (.app f x) (Demand.logical.app b u v))
  | pack {d : Sig} : Derivation (.ty d g s (.univ l)) → Join s (.sigma b c a e) →
      Derivation (.args d g [] [⟨b,a⟩,⟨c,e⟩] [x,y]) → Derivation (.tyAt conversion d g (.pack s x y) s)
  | usePack {D : Fams} : Join (S.at_ s) (.sigma b c l r) → Derivation (.use D S false s w) →
      Derivation (.use D S (Demand.input live b) x u) → Derivation (.use D S (Demand.input live c) y v) →
      Gives D.sig S.ctx b (S.at_ x) → Gives D.sig S.ctx c (S.at_ y) →
      Derivation (.use D S live (.pack s x y) (Demand.logical.pack b c u v))
  | split {d : Sig} : Derivation (.ty d g x ty) → Join ty (.sigma b c a u) →
      Derivation (.ty d (.index ty::g) m (.univ l)) →
      Derivation (.ty d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m)) →
      Derivation (.tyAt conversion d g (.split x m e) (Yuta.Term.subst [x] m))
  | useSplit {D : Fams} : Derivation (.ty D.sig S.ctx (S.at_ x) (.sigma b c a r)) →
      Derivation (.ty D.sig S.ctx (.sigma b c a r) (.univ l)) → Derivation (.use D S live x u) →
      Derivation (.use D (S.bind (.index (.sigma b c a r))) false m w) →
      Derivation (.use D ((S.bind ⟨b,a⟩).bind ⟨c,r⟩) live e v) →
      (Demand.fields live b c v) →
      Derivation (.use D S live (.split x m e) (Demand.logical.split u v))
  | fam {d : Sig} : d.find key = some f → Derivation (.args d g [] (f.shape.indices.map Binder.index) xs) →
      Derivation (.tyAt conversion d g (.fam key xs) (.univ 0))
  | useFam {D : Fams} : D.sig.find key = some f →
      Derivation (.pass D S false (f.shape.indices.map fun _ => .index) xs u) →
      Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Derivation (.use D S live (.fam key xs) zero)
  | intro {d : Sig} : d.find key = some f → f.shape.rows[j]? = some row →
      Derivation (.args d g [] (row.fields.map (Field.binding key)) xs) →
      Derivation (.tyAt conversion d g (.intro key j xs) (.fam key (row.result.map (Yuta.Term.subst xs.reverse))))
  | useIntro {D : Fams} : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Derivation (.pass D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u) →
      Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Derivation (.use D S live (.intro key j xs) u)
  | elim {d : Sig} : d.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Derivation (.ty d g x ty) → Join ty (.fam key ix) → (ix.take f.params).length = f.params →
      Idle f.params m →
      Derivation (.ty d g m (given .many [] (f.shape.indices.take f.params) (ix.take f.params) (Yuta.Term.subst (ix.take f.params).reverse (motiveTy key f l)))) →
      Derivation (.arms d g f.params (f.shape.indices.take f.params) key (ix.take f.params) m (f.shape.rows.zipIdx.zip (routes.zip bs))) →
      Derivation (.tyAt conversion d g (.elim key routes m bs x) (apps m (ix ++ [x])))
  | useElim {D : Fams} : D.sig.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Derivation (.use D S false m w) → Derivation (.use D S live x u) →
      Derivation (.bills D S live f.params key (f.shape.rows.zipIdx.zip (routes.zip bs)) ps) →
      Derivation (.use D S live (.elim key routes m bs x) (Demand.logical.elim u ps))
  -- A global and conversion have no usage rule. A visible redex has a
  -- separate demand because placing it may erase the entire argument.
  | global {d : Sig} : d.hole? key = some c → Derivation (.tyAt conversion d g (.global key) c.binding.ty)
  | conv {d : Sig} : Derivation (.ty d g t a) → Join a b → Derivation (.ty d g t b)
  | nil {d : Sig} : Derivation (.args d g seen [] [])
  | cons {d : Sig} : Derivation (.ty d g x (Yuta.Term.subst seen b.ty)) → Derivation (.args d g (x::seen) bs xs) →
      Derivation (.args d g seen (b::bs) (x::xs))
  | empty {d : Sig} : Derivation (.arms d g n Ps key ps m [])
  | branch {d : Sig} : branchScope n key ps row bits m = .ok s → Idle n arm →
      Derivation (.ty d g arm (given .once [] Ps ps (s.expected key j row m))) →
      Derivation (.arms d g n Ps key ps m rest) → Derivation (.arms d g n Ps key ps m (((row,j),bits,arm)::rest))
  | useRedex {D : Fams} : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Derivation (.ty D.sig S.ctx (S.at_ a) (.univ l)) →
      Derivation (.ty D.sig S.ctx (S.at_ x) (S.at_ a)) →
      Gives D.sig S.ctx b (S.at_ x) → Derivation (.use D S false a w) →
      Derivation (.use D S (Demand.input live b) x v) → Derivation (.use D (S.put b (S.at_ x)) live e u) →
      (Demand.substitution live b u) →
      Derivation (.use D S live (.app (.lam k b a e) x) (Demand.logical.redex b v u))
  | useNil {D : Fams} : Derivation (.pass D S live [] [] zero)
  | useCons {D : Fams} : Derivation (.use D S (Demand.input live b) x u) → Gives D.sig S.ctx b (S.at_ x) →
      Derivation (.pass D S live bs xs v) →
      Derivation (.pass D S live (b::bs) (x::xs) (Demand.logical.argument b u v))
  | useEmpty {D : Fams} : Derivation (.bills D S live n key [] [])
  | useBranch {D : Fams} : branchScope n key qs row bits m = .ok b → Derivation (.use D S live arm u) →
      Derivation (.bills D S live n key rest ps) →
      Derivation (.bills D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps))

/-- A complete final syntax rule, before any outer conversions. -/
abbrev Origin (d : Sig) (g : Ctx) (t a : Expr) := Derivation (.tyAt false d g t a)
abbrev Types (d : Sig) (g : Ctx) (t a : Expr) := Derivation (.ty d g t a)
abbrev Insts (d : Sig) (g : Ctx) (seen : List Expr) (bs : Ctx) (xs : List Expr) :=
  Derivation (.args d g seen bs xs)
abbrev Arms (d : Sig) (g : Ctx) (n : Nat) (Ps : List Expr) (k : String) (ps : List Expr) (m : Expr) (cs : Cases) :=
  Derivation (.arms d g n Ps k ps m cs)

def HasSort (J : Expr → Expr → Prop) (a : Expr) := ∃ l, J a (.univ l)

abbrev TypeOf (d : Sig) (g : Ctx) := HasSort (Types d g)

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Mode)

abbrev Admit (D : Fams) (S : Scope) (live : Bool) (t : Expr) (u : Uses) :=
  Derivation (.use D S live t u)
abbrev Hands (D : Fams) (S : Scope) (live : Bool) (ms : List Mode) (xs : List Expr) (u : Uses) :=
  Derivation (.pass D S live ms xs u)
abbrev Branches (D : Fams) (S : Scope) (live : Bool) (n : Nat) (k : String) (cs : Cases) (bs : Bills) :=
  Derivation (.bills D S live n k cs bs)

-- Introduction rules with the written judgment as the expected type.
-- At redex and split, unpack the universe witness into the typing child.
theorem Admit.redex {D : Fams} {S : Scope} {b a x live v w e u k} (ask : Asks D.sig S.ctx ⟨b,S.at_ a⟩)
    (ty : TypeOf D.sig S.ctx (S.at_ a)) (arg : Types D.sig S.ctx (S.at_ x) (S.at_ a))
    (give : Gives D.sig S.ctx b (S.at_ x)) (ann : Admit D S false a w)
    (val : Admit D S (Demand.input live b) x v) (body : Admit D (S.put b (S.at_ x)) live e u)
    (fit : Demand.substitution live b u) :
    Admit D S live (.app (.lam k b a e) x) (Demand.logical.redex b v u) :=
  ty.elim fun _ j => .useRedex ask j arg give ann val body fit
theorem Admit.split {D : Fams} {S : Scope} {x b c a e live u m w t v}
    (arg : Types D.sig S.ctx (S.at_ x) (.sigma b c a e)) (ty : TypeOf D.sig S.ctx (.sigma b c a e))
    (val : Admit D S live x u) (mot : Admit D (S.bind (.index (.sigma b c a e))) false m w)
    (body : Admit D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v)
    (fit : Demand.fields live b c v) :
    Admit D S live (.split x m t) (Demand.logical.split u v) :=
  ty.elim fun _ j => .useSplit arg j val mot body fit

end Yuta.Admission

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

inductive Formed (d : Sig) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Types d g b.ty (.univ l) → Formed d (b::g)

def Fresh (d : Sig) (k : String) := k ≠ self ∧ d.find k = none ∧ d.hole? k = none

/-- Declarations only mention their own telescope. -/
structure Tidy (d : Sig) : Prop where
  consts : ∀ k c, d.hole? k = some c → fixedAt 0 c.binding.ty = true
  fams : ∀ k f, d.find k = some f → uniform f.params f.shape = true ∧ familyScoped k f.shape = true

/-- The types of a telescope at any values. -/
def TelescopeFor (J : Expr → Expr → Prop) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => HasSort J (Yuta.Term.subst seen b.ty) ∧
      ∀ x, J x (Yuta.Term.subst seen b.ty) → TelescopeFor J (x::seen) bs

abbrev Telescope (d : Sig) (g : Ctx) := TelescopeFor (Types d g)

/-- A motive at the parameters `ps`. -/
abbrev Decl.motive (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  given .many [] (f.shape.indices.take f.params) ps (Yuta.Term.subst ps.reverse (motiveTy k f l))
abbrev Decl.arm (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  given .once [] (f.shape.indices.take f.params) ps (s.expected k j r m)

structure Schema (d : Sig) : Prop where
  consts : ∀ g k c, d.hole? k = some c → TypeOf d g c.binding.ty
  indices : ∀ g k f, d.find k = some f → Telescope d g [] (f.shape.indices.map Binder.index)
  fields : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, Telescope d g [] (r.fields.map (Field.binding k))
  result : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, ∀ xs, Insts d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (Yuta.Term.subst xs.reverse)))
  motive : ∀ g k f, d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps → ∀ l,
    TypeOf d g (f.motive k ps l)
  arm : ∀ g k f, Formed d g → d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps →
    ∀ m l, Types d g m (f.motive k ps l) → ∀ r i, f.shape.rows[i]? = some r → ∀ bits s, branchScope f.params k ps r bits m = .ok s →
    TypeOf d g (f.arm k ps s i r m)
  target : ∀ g k f, d.find k = some f → ∀ m l x ix, Types d g m (f.motive k (ix.take f.params) l) →
    TypeOf d g (.fam k ix) → Types d g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

/-- What the decision needs to know of the declarations. -/
structure Ready (d : Sig) : Prop where
  tidy : Tidy d
  strong : ∀ {g t a}, Formed d g → Types d g t a → SN t
  schema : Schema d

end Yuta.Typing
