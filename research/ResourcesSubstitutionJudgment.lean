import research.ResourcesSubstitutionBills

/-! Same binding and typing rules as the kernel. The premises on the
availability of values and types are now tests on substitutions. -/
namespace Yuta.Structural
open UK2 UK3 Expr Param OneContext
open YutaUsage (Mode)
open Origin (Plans unitAt noneUsed outer sum)

mutual
inductive Route (D : Fams) : Scope → Bool → Expr → Origin.Row → Prop where
  | var : i < S.names.length → Route D S live (.var i) (unitAt i)
  | univ : Route D S live (.univ l) noneUsed
  | pi : Hand D.sig (mask S.ctx) ⟨b,S.at_ a⟩ → Route D S false a u → Route D (S.bind ⟨b,S.at_ a⟩) false e v → Route D S live (.pi k b a e) noneUsed
  | sigma : Hand D.sig (mask S.ctx) ⟨b,S.at_ a⟩ → Hand D.sig (mask (⟨b,S.at_ a⟩::S.ctx)) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Route D S false a u → Route D (S.bind ⟨b,S.at_ a⟩) false e v → Route D S live (.sigma b c a e) noneUsed
  | lam : Hand D.sig (mask S.ctx) ⟨b,S.at_ a⟩ → Route D S false a u → Route D (S.bind ⟨b,S.at_ a⟩) live e v →
      (live = true → permit b (v 0) ∧ (k = .many → capture S.frame (outer v))) → Route D S live (.lam k b a e) (outer v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : Hand D.sig (mask S.ctx) ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      Provide D.sig (mask S.ctx) b (S.at_ x) → Route D S false a w → Route D S (live && Carries b) x v → Route D (S.put b (S.at_ x)) live e u →
      (live = true → permit b (u 0)) → Route D S live (.app (.lam k b a e) x) (sum (via b v) (outer u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a e) → Route D S live f u → Route D S (live && Carries b) x v →
      Provide D.sig (mask S.ctx) b (S.at_ x) → Route D S live (.app f x) (sum u (via b v))
  | pack : Join (S.at_ a) (.sigma b c l r) → Route D S false a w → Route D S (live && Carries b) x u → Route D S (live && Carries c) y v →
      Provide D.sig (mask S.ctx) b (S.at_ x) → Provide D.sig (mask S.ctx) c (S.at_ y) →
      Route D S live (.pack a x y) (sum (via b u) (via c v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a e) → TypeOf D.sig S.ctx (.sigma b c a e) → Route D S live x u →
      Route D (S.bind (.index (.sigma b c a e))) false m w → Route D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v →
      (live = true → permit b (v 1) ∧ permit c (v 0)) → Route D S live (.split x m t) (sum u (outer (outer v)))
  | fam : D.sig.find key = some f → Args D S false (f.shape.indices.map fun _ => .index) xs u → Supply D.sig (mask S.ctx) (D.need key) (xs.map S.at_) →
      Route D S live (.fam key xs) noneUsed
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Args D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → Supply D.sig (mask S.ctx) (D.need key) (xs.map S.at_) →
      Route D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Route D S false m w → Route D S live x u → Arms D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Route D S live (.elim key p m bs x) (sum u (arms ps))
/-- Arguments for binders of these modes. -/
inductive Args (D : Fams) : Scope → Bool → List Mode → List Expr → Origin.Row → Prop where
  | nil : Args D S live [] [] noneUsed
  | cons : Route D S (live && Carries b) x u → Provide D.sig (mask S.ctx) b (S.at_ x) → Args D S live bs xs v →
      Args D S live (b::bs) (x::xs) (sum (via b u) v)
inductive Arms (D : Fams) : Scope → Bool → Nat → String → Cases → Plans → Prop where
  | empty : Arms D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Route D S live arm u → Arms D S live n key rest ps →
      Arms D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end


def Valid (D : Fams) (S : Scope) (t a : Expr) :=
  Types D.sig S.ctx (S.at_ t) (S.at_ a) ∧
    ∃ v, Route D S true t v ∧ budget S.frame v

def Entry (D : Fams) (S : Scope) (i : Item) :=
  TypeOf D.sig S.ctx (S.at_ i.ty) ∧ (∃ v, Route D S false i.ty v) ∧
    ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧
      Provide D.sig (mask S.ctx) i.mode (S.at_ t) ∧ ∃ v, Route D S (Carries i.mode) t v ∧
        (Carries i.mode = true → reusable S.frame v)

inductive Module (D : Fams) : List Item → Prop where
  | nil : Module D []
  | cons : Module D is → Entry D (scope is) i → Module D (i::is)
end Yuta.Structural
