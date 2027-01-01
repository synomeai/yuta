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
open YutaUsage (Grant Q D rank Fits)

def zero : Uses := fun _ => 0
def plus (u v : Uses) : Uses := fun i => u i + v i
def times (a : D) (u : Uses) : Uses := fun i => a * u i
def delta (i : Nat) : Uses := fun j => if i == j then 1 else 0
def tail (u : Uses) : Uses := fun i => u (i+1)

/-- The arms of one elimination with what each uses. -/
abbrev Bills := List (List Grant × Uses)

namespace Usage

theorem absorb_iff (w x : Q) : w + x = w ↔ w = .many ∨ x = 0 := by
  cases w <;> cases x <;> decide

theorem absorb_channels {w x : D} :
    w + x = w ↔ ∀ c, x.get c ≠ 0 → w.get c = .many := by
  constructor
  · exact fun h c n => ((absorb_iff _ _).mp (congrArg (fun d : D => d.get c) h)).resolve_right n
  · intro h
    refine YutaUsage.Grade.ext fun c => (absorb_iff _ _).mpr ?_
    by_cases z : x.get c = 0
    · exact .inr z
    · exact .inl (h c z)

end Usage

/-- Observe the same two-channel sum either in full or through a projection. -/
def Absorbs {α : Type} (view : D → α) (frame : Ctx) (u : Uses) :=
  ∀ i b, frame[i]? = some b → view (b.mode.weight + u i) = view b.mode.weight

/-- The logical projection used by substitution. See Capture.iff_erased. -/
abbrev Capture := Absorbs (fun x => x.get 0)

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory
open YutaUsage (Fits)

def Budget (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → Fits b.mode (u i)

theorem Budget.nil {u : Uses} : Budget [] u := by simp [Budget]

/-- Uses that may be made any number of times. -/
abbrev Reusable := Absorbs id

def claimed (d : Sig) : Nat → Expr → Bool
  | n,.app f _ => claimed d (n+1) f
  | n,.global k => match d.hole? k with | some c => c.share == some n | none => false
  | _,_ => false

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls)

/-- What is known of the variables under a binder. -/
def under (m : Grant) (free : Nat → Bool) : Nat → Bool
  | 0 => m == .copied
  | i+1 => free i

/-- Admission follows type-producing terms. Normal forms instead consult
declared constants, optionally stopping at a depth bound during validation. -/
inductive CopyMode where
  | admission
  | normal
  | bounded (depth : Nat)

@[simp, inline] abbrev CopyMode.next : CopyMode → CopyMode
  | .bounded n => .bounded (n-1)
  | m => m

@[simp, inline] abbrev CopyMode.skip : CopyMode → Grant → Bool
  | .admission, b => !b.consumes
  | _, b => b == .index

@[simp, inline] abbrev CopyMode.extend : CopyMode → Grant → (Nat → Bool) → Nat → Bool
  | .admission, b, free => under b free
  | _, _, free => fun i => i != 0 && free (i-1)

/-- May values of this type be copied? Every marked family parameter must
exist and itself permit copying. -/
def copies (d : Sig) (free : Nat → Bool) (t : Expr) (mode : CopyMode := .admission) : Bool :=
  match mode, t with
  | .admission, .univ _ | .normal, .univ _ | .bounded (_+1), .univ _
  | .admission, .pi .many .. | .normal, .pi .many .. | .bounded (_+1), .pi .many .. => true
  | .admission, .var i | .normal, .var i | .bounded (_+1), .var i => free i
  | .admission, .fam k xs | .normal, .fam k xs | .bounded (_+1), .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then copies d free xs[i] mode.next else false
    | none => false
  | .admission, .sigma b c a e | .normal, .sigma b c a e | .bounded (_+1), .sigma b c a e => (mode.skip b || copies d free a mode.next) &&
      (mode.skip c || copies d (mode.extend b free) e mode.next)
  | .admission, .app f _ => copies d free f .admission
  | .admission, .lam _ _ _ e => copies d (under .index free) e .admission
  | .admission, _ => false
  | .bounded 0, _ => false
  | _, t => claimed d 0 t
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

theorem copies_pi {d free k b a t} :
    copies d free (.pi k b a t) = true ↔ k = .many := by
  rcases k.eq_once_or_many with rfl | rfl <;> simp [copies] <;> decide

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
  (b.mode.logical == .many) = true → Copyable d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def Gives (d : Sig) (g : Ctx) (m : Grant) (x : Expr) : Prop := m = .copied → Copyable d (marks g) x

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
  names : List Grant := []
  ctx : Ctx := []
  sub : Sub := .var

namespace Scope
def frame (S : Scope) : Ctx := S.names.map (⟨·,.univ 0⟩)
def at_ (S : Scope) (t : Expr) : Expr := place S.sub t
/-- An entry without a body. -/
def bind (S : Scope) (b : Binder) : Scope := ⟨b.mode::S.names,b::S.ctx,up S.sub⟩
/-- An entry with a body, given in its place. -/
def put (S : Scope) (m : Grant) (x : Expr) : Scope := ⟨m::S.names,S.ctx,Yuta.Metatheory.Sub.put S.sub x⟩
end Scope

/-- The least total for the branches of an `elim`. -/
def spent (ps : Bills) : Uses := charge (ps.map fun p => (p.1,⟨.univ 0,p.2⟩))

/-- Linear calculations common to a mathematical usage and its sparse
representation. No expression traversal or representation test. -/
structure Demand (α : Type) where
  add : α → α → α
  scale : YutaUsage.D → α → α
  drop : α → α
  arms : List (List Grant × α) → α

namespace Demand
variable {α : Type} (op : Demand α)

/-- A mode selects the premise before its result is scaled. Even when
the selected index is false the premise is required. -/
@[inline] abbrev input (live : Bool) (b : Grant) : Bool := live && b.consumes

/-- Discharge precisely the names introduced by each computation. -/
abbrev substitution (live : Bool) (b : Grant) (u : Uses) : Prop :=
  live = true → Fits b (u 0)

abbrev fields (live : Bool) (b c : Grant) (v : Uses) : Prop :=
  live = true → Fits b (v 1) ∧ Fits c (v 0)

/-- Argument use is checked once. Only the captured context is subject
to a second use, with the projection chosen by the accounting judgment. -/
abbrev closure (live : Bool) (capture : Uses → Prop) (k : Calls) (b : Grant) (v : Uses) : Prop :=
  live = true → Fits b (v 0) ∧ (k = .many → capture (tail v))

@[inline] abbrev argument (b : Grant) (x rest : α) := op.add (op.scale b.weight x) rest
@[inline] abbrev redex (b : Grant) (x body : α) := op.argument b x (op.drop body)
@[inline] abbrev app (b : Grant) (f x : α) := op.add f (op.scale b.weight x)
@[inline] abbrev pack (b c : Grant) (x y : α) := op.argument b x (op.scale c.weight y)
@[inline] abbrev split (x body : α) := op.add x (op.drop (op.drop body))
@[inline] abbrev elim (x : α) (ps : List (List Grant × α)) := op.add x (op.arms ps)

abbrev logical : Demand Uses := ⟨plus,times,tail,spent⟩
end Demand

def IsLambda : Expr → Bool | .lam .. => true | _ => false

end Yuta.Admission

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission
open YutaUsage (Grant Fits Calls)

/-- Extra premises supplied by a column of named declarations. They live
only in propositions. In particular a declared name can cost a slot even
when it has no body. -/
structure Named where
  sig : Sig
  act : Expr → Expr
  lookup : Ctx → String → Nat → Prop
  share : Ctx → Binder → Prop
  resources : Ctx → Ctx
  stable : Ctx → Expr → Prop
  normal : Ctx → Expr → Expr → Prop
  family : Ctx → Expr → Prop

/-- The same usage rules apply before and after placement. A column has
only locals in its context. A scope also has a substitution for names. -/
inductive Accounting where
  | placed (table : Fams)
  | named (column : Named)

namespace Accounting
abbrev sig : Accounting → Sig | .placed d => d.sig | .named c => c.sig
abbrev localAt (d : Accounting) (s : Scope) (i : Nat) : Prop := match d with
  | .placed _ => i < s.names.length
  | .named _ => s.ctx[i]?.isSome = true
abbrev act (d : Accounting) (s : Scope) : Expr → Expr := match d with
  | .placed _ => s.at_
  | .named c => c.act
abbrev bind (d : Accounting) (s : Scope) (b : Binder) : Scope := match d with
  | .placed _ => s.bind b
  | .named _ => {ctx := b :: s.ctx}
abbrev asks : Accounting → Ctx → Binder → Prop
  | .placed d => Asks d.sig
  | .named c => c.share
abbrev gives (d : Accounting) (s : Scope) (b : Grant) (x : Expr) : Prop := match d with
  | .placed d => Gives d.sig s.ctx b (s.at_ x)
  | .named _ => True
abbrev filled (d : Accounting) (s : Scope) (k : String) (xs : List Expr) : Prop := match d with
  | .placed d => Filled d.sig s.ctx (d.need k) (xs.map s.at_)
  | .named _ => True
abbrev closure (d : Accounting) (live : Bool) (s : Scope) : Calls → Grant → Uses → Prop :=
  Demand.closure live (match d with
    | .placed _ => Reusable s.frame
    | .named c => Capture (c.resources s.ctx))
abbrev regular (d : Accounting) (f a : Expr) (s : Scope) : Prop := match d with
  | .placed _ => IsLambda f = false
  | .named c => c.stable s.ctx a
abbrev pair (d : Accounting) (s : Scope) (x a : Expr) : Prop := match d with
  | .placed _ => Join (s.at_ x) a
  | .named c => c.normal s.ctx (c.act x) a
abbrev arity (d : Accounting) (n m : Nat) (s : Scope) (x : Expr) : Prop := match d with
  | .placed _ => n = m
  | .named c => n = m ∧ c.family s.ctx (c.act x)
end Accounting

/-- Raw typing inspects a placed term. Demand inspects the written term,
including the argument of a visible redex. Each can be queried separately. -/
inductive Claim where
  | tyAt (conversion : Bool) : Sig → Ctx → Expr → Expr → Claim
  | args : Sig → Ctx → List Expr → Ctx → List Expr → Claim
  | arms : Sig → Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Claim
  | stable : Named → Ctx → Expr → Claim
  | use : Accounting → Scope → Bool → Expr → Uses → Claim
  | pass : Accounting → Scope → Bool → List Grant → List Expr → Uses → Claim
  | bills : Accounting → Scope → Bool → Nat → String → Cases → Bills → Claim

/-- Only the final rule is restricted. The premises of a syntax rule
always allow conversion, even for a conversion-free conclusion. -/
abbrev Claim.ty := Claim.tyAt true

/-- The only choice between ordered signatures and raw declarations. -/
abbrev Resolution := Sig → String → Const → Prop
abbrev Selected : Resolution := fun d key c => d.hole? key = some c
def Listed : Resolution := fun d key c => c ∈ d.holes ∧ c.name = key

/-- A placed split checks the type of the pair. A column already
selects the stable representative when checking the subject. -/
abbrev Accounting.pairType (d : Accounting) (g : Ctx) (a : Expr) (l : Nat) : Claim :=
  match d with
  | .placed d => .ty d.sig g a (.univ l)
  | .named c => .stable c g a

/-- A motive at the parameters `ps`. -/
abbrev Decl.motive (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  given .many [] (f.shape.indices.take f.params) ps (Yuta.Term.subst ps.reverse (motiveTy k f l))
abbrev _root_.Yuta.Term.Branch.armType (s : Branch) (Ps ps : List Expr) (k : String) (j : Nat) (r : Row) (m : Expr) : Expr :=
  given .once [] Ps ps (s.expected k j r m)
abbrev Decl.arm (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  s.armType (f.shape.indices.take f.params) ps k j r m

/-- The raw relations must also cover inputs for which the other
projection has no witness. Keep the two conclusions adjacent. -/
inductive Derivation (resolve : Resolution) : Claim → Prop where
  | var {d : Sig} : g[i]? = some b → Derivation resolve (.tyAt conversion d g (.var i) (lift (i+1) b.ty))
  | stable {c : Named} : c.stable g a → Derivation resolve (.stable c g a)
  | useGlobal {c : Named} : c.lookup S.ctx key i → Derivation resolve (.use (.named c) S live (.global key) (delta i))
  | useVar {D : Accounting} : D.localAt S i → Derivation resolve (.use D S live (.var i) (delta i))
  | univ {d : Sig} : Derivation resolve (.tyAt conversion d g (.univ l) (.univ (l+1)))
  | useUniv {D : Accounting} : Derivation resolve (.use D S live (.univ l) zero)
  | pi {d : Sig} : Derivation resolve (.ty d g a (.univ l)) → Derivation resolve (.ty d (⟨b,a⟩::g) e (.univ r)) →
      Derivation resolve (.tyAt conversion d g (.pi k b a e) (.univ (max l r)))
  | usePi {D : Accounting} : D.asks S.ctx ⟨b,D.act S a⟩ → Derivation resolve (.use D S false a u) →
      Derivation resolve (.use D (D.bind S ⟨b,D.act S a⟩) false e v) → Derivation resolve (.use D S live (.pi k b a e) zero)
  | sigma {d : Sig} : Derivation resolve (.ty d g a (.univ l)) → Derivation resolve (.ty d (⟨b,a⟩::g) e (.univ r)) →
      Derivation resolve (.tyAt conversion d g (.sigma b c a e) (.univ (max l r)))
  | useSigma {D : Accounting} : D.asks S.ctx ⟨b,D.act S a⟩ → D.asks (⟨b,D.act S a⟩::S.ctx) ⟨c,D.act (D.bind S ⟨b,D.act S a⟩) e⟩ →
      Derivation resolve (.use D S false a u) → Derivation resolve (.use D (D.bind S ⟨b,D.act S a⟩) false e v) →
      Derivation resolve (.use D S live (.sigma b c a e) zero)
  | lam {d : Sig} : Derivation resolve (.ty d g a (.univ l)) → Derivation resolve (.ty d (⟨b,a⟩::g) e u) →
      Derivation resolve (.tyAt conversion d g (.lam k b a e) (.pi k b a u))
  | useLam {D : Accounting} : D.asks S.ctx ⟨b,D.act S a⟩ → Derivation resolve (.use D S false a u) →
      Derivation resolve (.use D (D.bind S ⟨b,D.act S a⟩) live e v) →
      (D.closure live S k b v) →
      Derivation resolve (.use D S live (.lam k b a e) (tail v))
  | app {d : Sig} : Derivation resolve (.ty d g f ty) → Join ty (.pi k b a e) → Derivation resolve (.args d g [] [⟨b,a⟩] [x]) →
      Derivation resolve (.tyAt conversion d g (.app f x) (Yuta.Term.subst [x] e))
  | useApp {D : Accounting} : D.regular f (.pi k b a e) S → Derivation resolve (.ty D.sig S.ctx (D.act S f) (.pi k b a e)) →
      Derivation resolve (.use D S live f u) → Derivation resolve (.use D S (Demand.input live b) x v) →
      D.gives S b x → Derivation resolve (.use D S live (.app f x) (Demand.logical.app b u v))
  | pack {d : Sig} : Derivation resolve (.ty d g s (.univ l)) → Join s (.sigma b c a e) →
      Derivation resolve (.args d g [] [⟨b,a⟩,⟨c,e⟩] [x,y]) → Derivation resolve (.tyAt conversion d g (.pack s x y) s)
  | usePack {D : Accounting} : D.pair S s (.sigma b c l r) → Derivation resolve (.use D S false s w) →
      Derivation resolve (.use D S (Demand.input live b) x u) → Derivation resolve (.use D S (Demand.input live c) y v) →
      D.gives S b x → D.gives S c y →
      Derivation resolve (.use D S live (.pack s x y) (Demand.logical.pack b c u v))
  | split {d : Sig} : Derivation resolve (.ty d g x ty) → Join ty (.sigma b c a u) →
      Derivation resolve (.ty d (.index ty::g) m (.univ l)) →
      Derivation resolve (.ty d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m)) →
      Derivation resolve (.tyAt conversion d g (.split x m e) (Yuta.Term.subst [x] m))
  | useSplit {D : Accounting} : Derivation resolve (.ty D.sig S.ctx (D.act S x) (.sigma b c a r)) →
      Derivation resolve (D.pairType S.ctx (.sigma b c a r) l) → Derivation resolve (.use D S live x u) →
      Derivation resolve (.use D (D.bind S (.index (.sigma b c a r))) false m w) →
      Derivation resolve (.use D (D.bind (D.bind S ⟨b,a⟩) ⟨c,r⟩) live e v) →
      (Demand.fields live b c v) →
      Derivation resolve (.use D S live (.split x m e) (Demand.logical.split u v))
  | fam {d : Sig} : d.find key = some f → Derivation resolve (.args d g [] (f.shape.indices.map Binder.index) xs) →
      Derivation resolve (.tyAt conversion d g (.fam key xs) (.univ 0))
  | useFam {D : Accounting} : D.sig.find key = some f →
      Derivation resolve (.pass D S false (f.shape.indices.map fun _ => .index) xs u) →
      D.filled S key xs →
      Derivation resolve (.use D S live (.fam key xs) zero)
  | intro {d : Sig} : d.find key = some f → f.shape.rows[j]? = some row →
      Derivation resolve (.args d g [] (row.fields.map (Field.binding key)) xs) →
      Derivation resolve (.tyAt conversion d g (.intro key j xs) (.fam key (row.result.map (Yuta.Term.subst xs.reverse))))
  | useIntro {D : Accounting} : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Derivation resolve (.pass D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u) →
      D.filled S key xs →
      Derivation resolve (.use D S live (.intro key j xs) u)
  | elim {d : Sig} : d.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Derivation resolve (.ty d g x ty) → Join ty (.fam key ix) → (ix.take f.params).length = f.params →
      Idle f.params m →
      Derivation resolve (.ty d g m (f.motive key (ix.take f.params) l)) →
      Derivation resolve (.arms d g f.params (f.shape.indices.take f.params) key (ix.take f.params) m (f.shape.rows.zipIdx.zip (routes.zip bs))) →
      Derivation resolve (.tyAt conversion d g (.elim key routes m bs x) (apps m (ix ++ [x])))
  | useElim {D : Accounting} : D.sig.find key = some f → routes.length = f.shape.rows.length → D.arity bs.length f.shape.rows.length S x →
      Derivation resolve (.use D S false m w) → Derivation resolve (.use D S live x u) →
      Derivation resolve (.bills D S live f.params key (f.shape.rows.zipIdx.zip (routes.zip bs)) ps) →
      Derivation resolve (.use D S live (.elim key routes m bs x) (Demand.logical.elim u ps))
  -- Only a column charges globals. A visible redex in a scope has a
  -- separate demand because placing it may erase the entire argument.
  | global {d : Sig} : resolve d key c → Derivation resolve (.tyAt conversion d g (.global key) c.binding.ty)
  | conv {d : Sig} : Derivation resolve (.ty d g t a) → Join a b → Derivation resolve (.ty d g t b)
  | nil {d : Sig} : Derivation resolve (.args d g seen [] [])
  | cons {d : Sig} : Derivation resolve (.ty d g x (Yuta.Term.subst seen b.ty)) → Derivation resolve (.args d g (x::seen) bs xs) →
      Derivation resolve (.args d g seen (b::bs) (x::xs))
  | empty {d : Sig} : Derivation resolve (.arms d g n Ps key ps m [])
  | branch {d : Sig} : branchScope n key ps row bits m = .ok s → Idle n arm →
      Derivation resolve (.ty d g arm (s.armType Ps ps key j row m)) →
      Derivation resolve (.arms d g n Ps key ps m rest) → Derivation resolve (.arms d g n Ps key ps m (((row,j),bits,arm)::rest))
  | useRedex {D : Fams} : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Derivation resolve (.ty D.sig S.ctx (S.at_ a) (.univ l)) →
      Derivation resolve (.ty D.sig S.ctx (S.at_ x) (S.at_ a)) →
      Gives D.sig S.ctx b (S.at_ x) → Derivation resolve (.use (.placed D) S false a w) →
      Derivation resolve (.use (.placed D) S (Demand.input live b) x v) → Derivation resolve (.use (.placed D) (S.put b (S.at_ x)) live e u) →
      (Demand.substitution live b u) →
      Derivation resolve (.use (.placed D) S live (.app (.lam k b a e) x) (Demand.logical.redex b v u))
  | useNil {D : Accounting} : Derivation resolve (.pass D S live [] [] zero)
  | useCons {D : Accounting} : Derivation resolve (.use D S (Demand.input live b) x u) → D.gives S b x →
      Derivation resolve (.pass D S live bs xs v) →
      Derivation resolve (.pass D S live (b::bs) (x::xs) (Demand.logical.argument b u v))
  | useEmpty {D : Accounting} : Derivation resolve (.bills D S live n key [] [])
  | useBranch {D : Accounting} : branchScope n key qs row bits m = .ok b → Derivation resolve (.use D S live arm u) →
      Derivation resolve (.bills D S live n key rest ps) →
      Derivation resolve (.bills D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps))

/-- A complete final syntax rule, before any outer conversions. -/
abbrev Origin (d : Sig) (g : Ctx) (t a : Expr) := Derivation Selected (.tyAt false d g t a)
abbrev TypesWith (resolve : Resolution) (d : Sig) (g : Ctx) (t a : Expr) := Derivation resolve (.ty d g t a)
abbrev InstsWith (resolve : Resolution) (d : Sig) (g : Ctx) (seen : List Expr) (bs : Ctx) (xs : List Expr) :=
  Derivation resolve (.args d g seen bs xs)
abbrev ArmsWith (resolve : Resolution) (d : Sig) (g : Ctx) (n : Nat) (Ps : List Expr) (k : String) (ps : List Expr) (m : Expr) (cs : Cases) :=
  Derivation resolve (.arms d g n Ps k ps m cs)

abbrev Types := TypesWith Selected
abbrev Insts := InstsWith Selected
abbrev Arms := ArmsWith Selected

def HasSort (J : Expr → Expr → Prop) (a : Expr) := ∃ l, J a (.univ l)

abbrev TypeOf (d : Sig) (g : Ctx) := HasSort (Types d g)

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Grant)

abbrev Admit (D : Fams) (S : Scope) (live : Bool) (t : Expr) (u : Uses) :=
  Derivation Selected (.use (.placed D) S live t u)
abbrev Hands (D : Fams) (S : Scope) (live : Bool) (ms : List Grant) (xs : List Expr) (u : Uses) :=
  Derivation Selected (.pass (.placed D) S live ms xs u)
abbrev Branches (D : Fams) (S : Scope) (live : Bool) (n : Nat) (k : String) (cs : Cases) (bs : Bills) :=
  Derivation Selected (.bills (.placed D) S live n k cs bs)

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

/-- Context formation depends only on the typing judgment over each suffix. -/
inductive FormedFor (J : Ctx → Expr → Expr → Prop) : Ctx → Prop where
  | nil : FormedFor J []
  | cons : FormedFor J g → J g b.ty (.univ l) → FormedFor J (b::g)

theorem FormedFor.map {J K : Ctx → Expr → Expr → Prop} {g} {f : Binder → Binder}
    (w : FormedFor J g)
    (send : ∀ {g b l}, J g (Binder.ty b) (.univ l) → K (g.map f) (f b).ty (.univ l)) :
    FormedFor K (g.map f) := by
  induction w with
  | nil => exact .nil
  | cons _ j ih => exact .cons ih (send j)

theorem FormedFor.close {J : Ctx → Expr → Expr → Prop} {xs g : Ctx} {t}
    (w : FormedFor J (xs ++ g))
    (pi : ∀ {g b a e l r}, J g a (.univ l) → J (⟨b,a⟩::g) e (.univ r) →
      J g (.pi .once b a e) (.univ (max l r)))
    (a : HasSort (J (xs ++ g)) t) :
    HasSort (J g) (xs.foldl (fun t b => .pi .once b.mode b.ty t) t) := by
  induction xs generalizing t with
  | nil => exact a
  | cons b bs ih =>
    cases w with
    | cons w j => obtain ⟨_,h⟩ := a; exact ih w ⟨_,pi j h⟩

abbrev Formed (d : Sig) := FormedFor (Types d)

/-- Each binder is checked after extending the context with earlier binders. -/
def TeleFor (P : Ctx → Expr → Prop) : Ctx → Ctx → Prop
  | _,[] => True
  | g,b::bs => P g b.ty ∧ TeleFor P (b::g) bs

theorem TeleFor.mono {P Q : Ctx → Expr → Prop} {g bs} (i : TeleFor P g bs)
    (f : ∀ {g a}, P g a → Q g a) : TeleFor Q g bs := by
  induction bs generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨f i.1,ih i.2⟩

abbrev SmallTele (J : Ctx → Expr → Expr → Prop) := TeleFor (fun g a => J g a (.univ 0))

abbrev IndexTypesFor (J : Ctx → Expr → Expr → Prop) (g : Ctx) (as : List Expr) :=
  SmallTele J g (as.map Binder.index)

/-- Fields are typed in order. The name used for recursive children and the
resolution of globals are independent of the field telescope. -/
def RowTypesWith (R : Resolution) (d : Sig) (key : String) (indices result : List Expr) :
    Ctx → List Field → Prop
  | g,[] => InstsWith R d g [] (indices.map Binder.index) result
  | g,.stored b::fs => TypesWith R d g b.ty (.univ 0) ∧ RowTypesWith R d key indices result (b::g) fs
  | g,.child m ix::fs => InstsWith R d g [] (indices.map Binder.index) ix ∧
      RowTypesWith R d key indices result (⟨m,.fam key ix⟩::g) fs

theorem scopeOK {n key ps row bits m s} (h : branchScope n key ps row bits m = .ok s) :
    bits.take n = List.replicate n false ∧ bits.length = row.fields.length ∧
      Yuta.Term.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s := by
  unfold branchScope at h
  by_cases g : (bits.take n == List.replicate n false && bits.length == row.fields.length) = true
  · simp only [Bool.and_eq_true,beq_iff_eq] at g
    simp [g.1,g.2] at h
    exact ⟨g.1,g.2,h⟩
  · simp only [Bool.not_eq_true] at g
    simp [g,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h

theorem scopeOf {n key ps row bits m s} (a : bits.take n = List.replicate n false) (b : bits.length = row.fields.length)
    (c : Yuta.Term.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s) :
    branchScope n key ps row bits m = .ok s := by
  unfold branchScope
  simp [a,b,c]

/-- Changing the motive and initial branch preserves success. Equal recursive modes
and equal variable layouts are preserved independently. -/
theorem growTransport {key m s fs bits t} (h : Yuta.Term.grow key m s fs bits = .ok t)
    (w : Expr) (r : Branch) :
    ∃ u, Yuta.Term.grow key w r fs bits = .ok u ∧
      (s.recursive = r.recursive → u.recursive = t.recursive) ∧
      (s.ctx.length = r.ctx.length → s.originals = r.originals →
        t.ctx.length = u.ctx.length ∧ t.originals = u.originals) := by
  induction fs generalizing bits s r with
  | nil =>
    cases bits <;> simp [Yuta.Term.grow,throw] at h
    subst t
    exact ⟨_,by rw [Yuta.Term.grow],Eq.symm,fun l e => ⟨l,e⟩⟩
  | cons f fs ih =>
    cases bits with
    | nil => simp [Yuta.Term.grow,throw] at h
    | cons b bs =>
      cases b
      case' true => cases f
      case stored => rw [Yuta.Term.grow] at h; contradiction
      all_goals
        rw [Yuta.Term.grow] at h ⊢
        generalize hr : Branch.push r _ _ = r'
        refine Exists.imp (fun u => ?_) (ih h r')
        rintro ⟨g,a,c⟩
        subst r'
        exact ⟨g,fun e => a (by simp [Branch.push,e]),
          fun l e => c (by simp [Branch.push,Binder.descend,l]) (by simp [Branch.push,Binder.descend,e])⟩

theorem scopeTransport {n k qs qs' r bits m m' b} (h : branchScope n k qs r bits m = .ok b) :
    ∃ b', branchScope n k qs' r bits m' = .ok b' ∧ b'.recursive = b.recursive := by
  obtain ⟨x,y,z⟩ := scopeOK h
  obtain ⟨o,p,q,_⟩ := growTransport z m' {originals := qs'.reverse}
  exact ⟨o,scopeOf x y p,q rfl⟩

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

structure Schema (d : Sig) : Prop where
  consts : ∀ g k c, d.hole? k = some c → TypeOf d g c.binding.ty
  indices : ∀ g k f, d.find k = some f → TelescopeFor (Types d g) [] (f.shape.indices.map Binder.index)
  fields : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, TelescopeFor (Types d g) [] (r.fields.map (Field.binding k))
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
