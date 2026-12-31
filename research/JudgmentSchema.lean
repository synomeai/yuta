import Yuta.Kernel.Terms

-- Independent reference rules for Rebuild and the projection audit. The conversion and resource premises are parameters.
namespace Yuta.Foundation.Schema
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Yuta.Typing
open YutaUsage (Mode Fits Calls)

abbrev Rel := Expr → Expr → Prop
mutual
inductive Ty (cv : Rel) (d : Sig) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Ty cv d g (.var i) (lift (i+1) b.ty)
  | global : d.hole? key = some c → Ty cv d g (.global key) c.binding.ty
  | univ : Ty cv d g (.univ l) (.univ (l+1))
  | pi : Ty cv d g a (.univ l) → Ty cv d (⟨b,a⟩::g) e (.univ r) → Ty cv d g (.pi k b a e) (.univ (max l r))
  | sigma : Ty cv d g a (.univ l) → Ty cv d (⟨b,a⟩::g) e (.univ r) → Ty cv d g (.sigma b c a e) (.univ (max l r))
  | lam : Ty cv d g a (.univ l) → Ty cv d (⟨b,a⟩::g) e u → Ty cv d g (.lam k b a e) (.pi k b a u)
  | app : Ty cv d g f ty → cv ty (.pi k b a e) → Args cv d g [] [⟨b,a⟩] [x] → Ty cv d g (.app f x) (Yuta.Term.subst [x] e)
  | pack : Ty cv d g s (.univ l) → cv s (.sigma b c a e) → Args cv d g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Ty cv d g (.pack s x y) s
  | split : Ty cv d g x ty → cv ty (.sigma b c a u) → Ty cv d (.index ty::g) m (.univ l) →
      Ty cv d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) → Ty cv d g (.split x m e) (Yuta.Term.subst [x] m)
  | fam : d.find key = some f → Args cv d g [] (f.shape.indices.map Binder.index) xs → Ty cv d g (.fam key xs) (.univ 0)
  | intro : d.find key = some f → f.shape.rows[j]? = some row → Args cv d g [] (row.fields.map (Field.binding key)) xs →
      Ty cv d g (.intro key j xs) (.fam key (row.result.map (Yuta.Term.subst xs.reverse)))
  /-- The parameters `ps` are read from the type of the subject. -/
  | elim : d.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Ty cv d g x ty → cv ty (.fam key ix) → (ix.take f.params).length = f.params →
      Idle f.params m → Ty cv d g m (given .many [] (f.shape.indices.take f.params) (ix.take f.params) (Yuta.Term.subst (ix.take f.params).reverse (motiveTy key f l))) →
      CasesOK cv d g f.params (f.shape.indices.take f.params) key (ix.take f.params) m (f.shape.rows.zipIdx.zip (routes.zip bs)) →
      Ty cv d g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Ty cv d g t a → cv a b → Ty cv d g t b
inductive Args (cv : Rel) (d : Sig) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Args cv d g seen [] []
  | cons : Ty cv d g x (Yuta.Term.subst seen b.ty) → Args cv d g (x::seen) bs xs → Args cv d g seen (b::bs) (x::xs)
inductive CasesOK (cv : Rel) (d : Sig) : Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Prop where
  | empty : CasesOK cv d g n Ps key ps m []
  | branch : branchScope n key ps row bits m = .ok s → Idle n arm → Ty cv d g arm (given .once [] Ps ps (s.expected key j row m)) →
      CasesOK cv d g n Ps key ps m rest → CasesOK cv d g n Ps key ps m (((row,j),bits,arm)::rest)
end

open Yuta.Admission
structure API where
  rel : Rel
  path : Rel
  ty : Sig → Ctx → Expr → Expr → Prop

def IsType (q : API) (d : Sig) (g : Ctx) (a : Expr) := ∃ l, q.ty d g a (.univ l)
def Copy (q : API) (d : Sig) (free : Nat → Bool) (a : Expr) :=
  ∃ n, q.path a n ∧ copies d free n = true
def AsksQ (q : API) (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true → Copy q d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def GivesQ (q : API) (d : Sig) (g : Ctx) (m : Mode) (x : Expr) : Prop := m = .copied → Copy q d (marks g) x

def FilledQ (q : API) (d : Sig) (g : Ctx) (need : List Nat) (xs : List Expr) : Prop :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copy q d (marks g) x

mutual
inductive Use (q : API) (D : Fams) : Scope → Bool → Expr → Uses → Prop where
  | var : i < S.names.length → Use q D S live (.var i) (delta i)
  | univ : Use q D S live (.univ l) zero
  | pi : AsksQ q D.sig S.ctx ⟨b,S.at_ a⟩ → Use q D S false a u → Use q D (S.bind ⟨b,S.at_ a⟩) false e v → Use q D S live (.pi k b a e) zero
  | sigma : AsksQ q D.sig S.ctx ⟨b,S.at_ a⟩ → AsksQ q D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Use q D S false a u → Use q D (S.bind ⟨b,S.at_ a⟩) false e v → Use q D S live (.sigma b c a e) zero
  | lam : AsksQ q D.sig S.ctx ⟨b,S.at_ a⟩ → Use q D S false a u → Use q D (S.bind ⟨b,S.at_ a⟩) live e v →
      (live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))) → Use q D S live (.lam k b a e) (tail v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : AsksQ q D.sig S.ctx ⟨b,S.at_ a⟩ → IsType q D.sig S.ctx (S.at_ a) → q.ty D.sig S.ctx (S.at_ x) (S.at_ a) →
      GivesQ q D.sig S.ctx b (S.at_ x) → Use q D S false a w → Use q D S (live && b.consumes) x v → Use q D (S.put b (S.at_ x)) live e u →
      (live = true → Fits b (u 0)) → Use q D S live (.app (.lam k b a e) x) (plus (times b.weight v) (tail u))
  | app : IsLambda f = false → q.ty D.sig S.ctx (S.at_ f) (.pi k b a e) → Use q D S live f u → Use q D S (live && b.consumes) x v →
      GivesQ q D.sig S.ctx b (S.at_ x) → Use q D S live (.app f x) (plus u (times b.weight v))
  | pack : q.rel (S.at_ a) (.sigma b c l r) → Use q D S false a w → Use q D S (live && b.consumes) x u → Use q D S (live && c.consumes) y v →
      GivesQ q D.sig S.ctx b (S.at_ x) → GivesQ q D.sig S.ctx c (S.at_ y) →
      Use q D S live (.pack a x y) (plus (times b.weight u) (times c.weight v))
  | split : q.ty D.sig S.ctx (S.at_ x) (.sigma b c a e) → IsType q D.sig S.ctx (.sigma b c a e) → Use q D S live x u →
      Use q D (S.bind (.index (.sigma b c a e))) false m w → Use q D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v →
      (live = true → Fits b (v 1) ∧ Fits c (v 0)) → Use q D S live (.split x m t) (plus u (tail (tail v)))
  | fam : D.sig.find key = some f → Pass q D S false (f.shape.indices.map fun _ => .index) xs u → FilledQ q D.sig S.ctx (D.need key) (xs.map S.at_) →
      Use q D S live (.fam key xs) zero
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Pass q D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → FilledQ q D.sig S.ctx (D.need key) (xs.map S.at_) →
      Use q D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Use q D S false m w → Use q D S live x u → BillsOK q D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Use q D S live (.elim key p m bs x) (plus u (spent ps))
/-- Arguments for binders of these modes. -/
inductive Pass (q : API) (D : Fams) : Scope → Bool → List Mode → List Expr → Uses → Prop where
  | nil : Pass q D S live [] [] zero
  | cons : Use q D S (live && b.consumes) x u → GivesQ q D.sig S.ctx b (S.at_ x) → Pass q D S live bs xs v →
      Pass q D S live (b::bs) (x::xs) (plus (times b.weight u) v)
inductive BillsOK (q : API) (D : Fams) : Scope → Bool → Nat → String → Cases → Bills → Prop where
  | empty : BillsOK q D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Use q D S live arm u → BillsOK q D S live n key rest ps →
      BillsOK q D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end
end Yuta.Foundation.Schema
