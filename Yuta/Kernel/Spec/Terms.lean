import Yuta.Kernel.Spec.Typing

/-! The rules of the form with one context.

    Γ ::= · | Γ, x :ᵐ A [:= t]

A term is written with the names of Γ. It is typed with every visible body in
its place, over the entries that have no body, and it pays for the names. A
redex `(λ x. e) t` is the second way to put a body into the context. An entry is
accepted by `ItemOK`, a module by `Built`, a term over it by `TermOK`. -/

namespace UK3
open UK2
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

end UK3

namespace Param
open UK2 UK3
open YutaUsage (Fits)

def Budget (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → Fits b.mode (u i)

/-- Uses that may be made any number of times. -/
def Reusable (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b → (u i).get 0 ≠ 0 →
  b.mode.weight.get 0 = .many ∧ Fits b.mode (u i)

end Param

namespace OneContext
open UK2 UK3 Expr Param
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

/-- `x` for the newest variable, `s` for the older ones. -/
def put (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

mutual
/-- The term with `s` for its variables and every visible body in its place. -/
def place (s : Sub) : Expr → Expr
  | .var i => s i
  | .global k => .global k
  | .univ l => .univ l
  | .pi k b a e => .pi k b (place s a) (place (up s) e)
  | .lam k b a e => .lam k b (place s a) (place (up s) e)
  | .sigma b c a e => .sigma b c (place s a) (place (up s) e)
  | .app (.lam _ _ _ e) x => place (put s (place s x)) e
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
def put (S : Scope) (m : Mode) (x : Expr) : Scope := ⟨m::S.names,S.ctx,OneContext.put S.sub x⟩
end Scope

/-- The least total for the branches of an `elim`. -/
def spent (ps : Bills) : Uses := charge (ps.map fun p => (p.1,⟨.univ 0,p.2⟩))

def IsLambda : Expr → Bool | .lam .. => true | _ => false

mutual
/-- `t` shows its evidence and pays `u` for the names. -/
inductive Admit (D : Fams) : Scope → Bool → Expr → Uses → Prop where
  | var : i < S.names.length → Admit D S live (.var i) (delta i)
  | univ : Admit D S live (.univ l) zero
  | pi : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.pi k b a e) zero
  | sigma : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Asks D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.sigma b c a e) zero
  | lam : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) live e v →
      (live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))) → Admit D S live (.lam k b a e) (tail v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S false a w → Admit D S (live && b.consumes) x v → Admit D (S.put b (S.at_ x)) live e u →
      (live = true → Fits b (u 0)) → Admit D S live (.app (.lam k b a e) x) (plus (times b.weight v) (tail u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a e) → Admit D S live f u → Admit D S (live && b.consumes) x v →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S live (.app f x) (plus u (times b.weight v))
  | pack : Join (S.at_ a) (.sigma b c l r) → Admit D S false a w → Admit D S (live && b.consumes) x u → Admit D S (live && c.consumes) y v →
      Gives D.sig S.ctx b (S.at_ x) → Gives D.sig S.ctx c (S.at_ y) →
      Admit D S live (.pack a x y) (plus (times b.weight u) (times c.weight v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a e) → TypeOf D.sig S.ctx (.sigma b c a e) → Admit D S live x u →
      Admit D (S.bind (.index (.sigma b c a e))) false m w → Admit D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v →
      (live = true → Fits b (v 1) ∧ Fits c (v 0)) → Admit D S live (.split x m t) (plus u (tail (tail v)))
  | fam : D.sig.find key = some f → Hands D S false (f.shape.indices.map fun _ => .index) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.fam key xs) zero
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Hands D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Admit D S false m w → Admit D S live x u → Branches D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Admit D S live (.elim key p m bs x) (plus u (spent ps))
/-- Arguments for binders of these modes. -/
inductive Hands (D : Fams) : Scope → Bool → List Mode → List Expr → Uses → Prop where
  | nil : Hands D S live [] [] zero
  | cons : Admit D S (live && b.consumes) x u → Gives D.sig S.ctx b (S.at_ x) → Hands D S live bs xs v →
      Hands D S live (b::bs) (x::xs) (plus (times b.weight u) v)
inductive Branches (D : Fams) : Scope → Bool → Nat → String → Cases → Bills → Prop where
  | empty : Branches D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Admit D S live arm u → Branches D S live n key rest ps →
      Branches D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

/-- An entry as it is written: `x :ᵐ A` or `x :ᵐ A := t`. -/
structure Item where
  mode : Mode
  ty : Expr
  body : Option Expr := none

def Scope.add (S : Scope) (i : Item) : Scope := match i.body with
  | none => S.bind ⟨i.mode,S.at_ i.ty⟩
  | some t => S.put i.mode (S.at_ t)

def scope : List Item → Scope
  | [] => {}
  | i::is => (scope is).add i

/-- What an entry must satisfy. No entry asks for evidence that its own values
can be copied: a body stands at every mention. -/
structure ItemOK (D : Fams) (S : Scope) (i : Item) : Prop where
  type : TypeOf D.sig S.ctx (S.at_ i.ty)
  shown : ∃ u, Admit D S false i.ty u
  body : ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧ Gives D.sig S.ctx i.mode (S.at_ t) ∧
    ∃ u, Admit D S i.mode.consumes t u ∧ (i.mode.consumes = true → Reusable S.frame u)

inductive Built (D : Fams) : List Item → Prop where
  | nil : Built D []
  | cons : Built D is → ItemOK D (scope is) i → Built D (i::is)

/-- The table of families is closed: what a family needs of a Spec is a parameter. -/
structure Table (D : Fams) : Prop where
  ready : Ready D.sig
  plain : Plain D.sig
  closed : D.sig.holes = []

/-- A term of the written type `a`, accepted over a module. -/
structure TermOK (D : Fams) (S : Scope) (t a : Expr) (u : Uses) : Prop where
  typed : Types D.sig S.ctx (S.at_ t) (S.at_ a)
  admit : Admit D S true t u
  budget : Budget S.frame u

end OneContext
