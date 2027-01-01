import Yuta.Kernel_Terms

/-! The syntax of a route is independent of how permission and copying are
decided. Each presentation supplies operations on its own usage representation. -/
namespace Yuta.Origin
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing Yuta.Admission
open YutaUsage (Grant)

/-- One route judgment for exact counts and structural observations.
The carrier is a single variable's bill. A row assigns one bill per variable. -/
structure Rules (A : Type) where
  unit : Nat → Nat → A
  add : (Nat → A) → (Nat → A) → Nat → A
  ask : Sig → Ctx → Binder → Prop
  copy : Sig → Ctx → Expr → Prop
  active : Grant → Bool
  permit : Grant → A → Prop
  through : Grant → (Nat → A) → Nat → A
  spend : List (List Grant × (Nat → A)) → Nat → A

namespace Rules

def outer {A : Type} (u : Nat → A) : Nat → A := fun i => u (i+1)
variable {A : Type}

/-- No branches contribute any demand. -/
def zero (r : Rules A) := r.spend []

/-- Charge the full allowance at each position before testing extra uses. -/
def reusable (r : Rules A) (g : Ctx) (u : Nat → A) :=
  ∀ i b, g[i]? = some b →
    r.permit b.mode (r.add (r.through b.mode (r.unit i)) u i)

/-- A marked argument and each selected family argument must pass the same test. -/
def give (r : Rules A) (δ : Sig) (g : Ctx) (b : Grant) (x : Expr) :=
  b = .copied → r.copy δ g x

def fill (r : Rules A) (δ : Sig) (g : Ctx) (ns : List Nat) (xs : List Expr) :=
  ∀ i ∈ ns, ∀ x, xs[i]? = some x → r.copy δ g x

mutual
inductive Route (r : Rules A) (D : Fams) : Scope → Bool → Expr → (Nat → A) → Prop where
  | var : i < S.names.length → Route r D S live (.var i) (r.unit i)
  | univ : Route r D S live (.univ l) r.zero
  | pi : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) false body v → Route r D S live (.pi k b a body) r.zero
  | sigma : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → r.ask D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ body⟩ →
      Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) false body v → Route r D S live (.sigma b c a body) r.zero
  | lam : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) live body v →
      (live = true → r.permit b (v 0) ∧ (k = .many → r.reusable S.frame (outer v))) → Route r D S live (.lam k b a body) (outer v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      r.give D.sig S.ctx b (S.at_ x) → Route r D S false a w → Route r D S (live && r.active b) x v → Route r D (S.put b (S.at_ x)) live body u →
      (live = true → r.permit b (u 0)) → Route r D S live (.app (.lam k b a body) x) (r.add (r.through b v) (outer u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a body) → Route r D S live f u → Route r D S (live && r.active b) x v →
      r.give D.sig S.ctx b (S.at_ x) → Route r D S live (.app f x) (r.add u (r.through b v))
  | pack : Join (S.at_ a) (.sigma b c l right) → Route r D S false a w → Route r D S (live && r.active b) x u → Route r D S (live && r.active c) y v →
      r.give D.sig S.ctx b (S.at_ x) → r.give D.sig S.ctx c (S.at_ y) →
      Route r D S live (.pack a x y) (r.add (r.through b u) (r.through c v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a body) → TypeOf D.sig S.ctx (.sigma b c a body) → Route r D S live x u →
      Route r D (S.bind (.index (.sigma b c a body))) false m w → Route r D ((S.bind ⟨b,a⟩).bind ⟨c,body⟩) live t v →
      (live = true → r.permit b (v 1) ∧ r.permit c (v 0)) → Route r D S live (.split x m t) (r.add u (outer (outer v)))
  | fam : D.sig.find key = some f → Args r D S false (f.shape.indices.map fun _ => .index) xs u → r.fill D.sig S.ctx (D.need key) (xs.map S.at_) →
      Route r D S live (.fam key xs) r.zero
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Args r D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → r.fill D.sig S.ctx (D.need key) (xs.map S.at_) →
      Route r D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Route r D S false m w → Route r D S live x u → Arms r D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Route r D S live (.elim key p m bs x) (r.add u (r.spend ps))
/-- Arguments for binders of these modes. -/
inductive Args (r : Rules A) (D : Fams) : Scope → Bool → List Grant → List Expr → (Nat → A) → Prop where
  | nil : Args r D S live [] [] r.zero
  | cons : Route r D S (live && r.active b) x u → r.give D.sig S.ctx b (S.at_ x) → Args r D S live bs xs v →
      Args r D S live (b::bs) (x::xs) (r.add (r.through b u) v)
inductive Arms (r : Rules A) (D : Fams) : Scope → Bool → Nat → String → Cases → List (List Grant × (Nat → A)) → Prop where
  | empty : Arms r D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Route r D S live arm u → Arms r D S live n key rest ps →
      Arms r D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

/-- Keep the bill when comparing representations, quantify it for acceptance. -/
def ValidAt (r : Rules A) (D : Fams) (S : Scope) (t a : Expr) (v : Nat → A) :=
  Types D.sig S.ctx (S.at_ t) (S.at_ a) ∧ Route r D S true t v ∧ (∀ i b, S.frame[i]? = some b → r.permit b.mode (v i))

def Valid (r : Rules A) (D : Fams) (S : Scope) (t a : Expr) :=
  ∃ v, ValidAt r D S t a v

def Entry (r : Rules A) (D : Fams) (S : Scope) (i : Item) :=
  TypeOf D.sig S.ctx (S.at_ i.ty) ∧ (∃ v, Route r D S false i.ty v) ∧
    ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧
      r.give D.sig S.ctx i.mode (S.at_ t) ∧ ∃ v, Route r D S (r.active i.mode) t v ∧
        (r.active i.mode = true → r.reusable S.frame v)

abbrev Module (r : Rules A) (D : Fams) := BuiltWith (Entry r D)
end Rules
end Yuta.Origin
