import research.ResourceOrigin.Arms

/-! The syntax of a route is independent of how permission and copying are
decided. Each presentation supplies its own operations on path classes. -/
namespace Yuta.Origin
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing Yuta.Admission
open YutaUsage (Mode)

structure Rules where
  ask : Sig → Ctx → Binder → Prop
  give : Sig → Ctx → Mode → Expr → Prop
  fill : Sig → Ctx → List Nat → List Expr → Prop
  active : Mode → Bool
  permit : Mode → Shape → Prop
  through : Mode → Row → Row
  spend : Plans → Row
  captures : Ctx → Row → Prop
  budget : Ctx → Row → Prop
  reusable : Ctx → Row → Prop

namespace Rules
mutual
inductive Route (r : Rules) (D : Fams) : Scope → Bool → Expr → Origin.Row → Prop where
  | var : i < S.names.length → Route r D S live (.var i) (unitAt i)
  | univ : Route r D S live (.univ l) noneUsed
  | pi : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) false body v → Route r D S live (.pi k b a body) noneUsed
  | sigma : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → r.ask D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ body⟩ →
      Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) false body v → Route r D S live (.sigma b c a body) noneUsed
  | lam : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → Route r D S false a u → Route r D (S.bind ⟨b,S.at_ a⟩) live body v →
      (live = true → r.permit b (v 0) ∧ (k = .many → r.captures S.frame (outer v))) → Route r D S live (.lam k b a body) (outer v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : r.ask D.sig S.ctx ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      r.give D.sig S.ctx b (S.at_ x) → Route r D S false a w → Route r D S (live && r.active b) x v → Route r D (S.put b (S.at_ x)) live body u →
      (live = true → r.permit b (u 0)) → Route r D S live (.app (.lam k b a body) x) (sum (r.through b v) (outer u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a body) → Route r D S live f u → Route r D S (live && r.active b) x v →
      r.give D.sig S.ctx b (S.at_ x) → Route r D S live (.app f x) (sum u (r.through b v))
  | pack : Join (S.at_ a) (.sigma b c l right) → Route r D S false a w → Route r D S (live && r.active b) x u → Route r D S (live && r.active c) y v →
      r.give D.sig S.ctx b (S.at_ x) → r.give D.sig S.ctx c (S.at_ y) →
      Route r D S live (.pack a x y) (sum (r.through b u) (r.through c v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a body) → TypeOf D.sig S.ctx (.sigma b c a body) → Route r D S live x u →
      Route r D (S.bind (.index (.sigma b c a body))) false m w → Route r D ((S.bind ⟨b,a⟩).bind ⟨c,body⟩) live t v →
      (live = true → r.permit b (v 1) ∧ r.permit c (v 0)) → Route r D S live (.split x m t) (sum u (outer (outer v)))
  | fam : D.sig.find key = some f → Args r D S false (f.shape.indices.map fun _ => .index) xs u → r.fill D.sig S.ctx (D.need key) (xs.map S.at_) →
      Route r D S live (.fam key xs) noneUsed
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Args r D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → r.fill D.sig S.ctx (D.need key) (xs.map S.at_) →
      Route r D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Route r D S false m w → Route r D S live x u → Arms r D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Route r D S live (.elim key p m bs x) (sum u (r.spend ps))
/-- Arguments for binders of these modes. -/
inductive Args (r : Rules) (D : Fams) : Scope → Bool → List Mode → List Expr → Origin.Row → Prop where
  | nil : Args r D S live [] [] noneUsed
  | cons : Route r D S (live && r.active b) x u → r.give D.sig S.ctx b (S.at_ x) → Args r D S live bs xs v →
      Args r D S live (b::bs) (x::xs) (sum (r.through b u) v)
inductive Arms (r : Rules) (D : Fams) : Scope → Bool → Nat → String → Cases → Plans → Prop where
  | empty : Arms r D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Route r D S live arm u → Arms r D S live n key rest ps →
      Arms r D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

def Valid (r : Rules) (D : Fams) (S : Scope) (t a : Expr) :=
  Types D.sig S.ctx (S.at_ t) (S.at_ a) ∧
    ∃ v, Route r D S true t v ∧ r.budget S.frame v

def Entry (r : Rules) (D : Fams) (S : Scope) (i : Item) :=
  TypeOf D.sig S.ctx (S.at_ i.ty) ∧ (∃ v, Route r D S false i.ty v) ∧
    ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧
      r.give D.sig S.ctx i.mode (S.at_ t) ∧ ∃ v, Route r D S (r.active i.mode) t v ∧
        (r.active i.mode = true → r.reusable S.frame v)

abbrev Module (r : Rules) (D : Fams) := BuiltWith (Entry r D)
end Rules
end Yuta.Origin

namespace Yuta.Rebuilt
open Yuta.Admission Yuta.Origin

abbrev rules : Rules :=
  ⟨Asks, Gives, Filled, active, fun b => permits (policy b), through, spend, captures, budget, reusable⟩

abbrev Route := Rules.Route rules
abbrev Valid := Rules.Valid rules
abbrev Entry := Rules.Entry rules
abbrev Module := Rules.Module rules
end Yuta.Rebuilt
