import Yuta.Kernel.OneContext.Walk

namespace OneContext
open UK2 UK3 Param
open YutaUsage (Mode)

variable {D E : Fams} {S T : Scope}

private theorem Hands.emptyAt {live ms u} (h : Hands D S live ms [] u) :
    Hands E T live ms [] u := by
  cases h
  exact .nil

private theorem Hands.unused {live ms u} (h : Hands D S live ms [] u) :
    u = zero := by cases h; rfl

/-- 引数のない構成子は、先行する定義の置換を読まない。 -/
theorem ItemOK.constantAt {m : Mode} {k g : String} {j : Nat}
    (h : ItemOK D S ⟨m,.fam k [],some (.intro g j [])⟩)
    (ctx : S.ctx = T.ctx) (sig : D.sig = E.sig) :
    ItemOK E T ⟨m,.fam k [],some (.intro g j [])⟩ := by
  obtain ⟨ty,⟨u,a⟩,body⟩ := h
  refine ⟨?_,⟨u,?_⟩,?_⟩
  · rw [← ctx,← sig]
    exact ty
  · cases a with
    | fam f args filled =>
      apply Admit.fam (sig ▸ f) args.emptyAt
      intro i _ x e
      simp at e
  · intro t eq
    cases eq
    obtain ⟨types,gives,v,b,r⟩ := body _ rfl
    refine ⟨?_,?_,v,?_,?_⟩
    · rw [← ctx,← sig]; exact types
    · rw [← ctx,← sig]; exact gives
    · cases b with
      | intro f row args filled =>
        apply Admit.intro (sig ▸ f) row args.emptyAt
        intro i _ x e
        simp at e
    · cases b with
      | intro _ _ args _ =>
        have z := args.unused
        subst v
        exact fun _ _ _ _ ne => False.elim (ne rfl)

/-- 途中の本体だけが変わっても、この宣言を追加できるかどうかは同じ。 -/
theorem constant_push (ok : Ready D.sig) (a b : Module D)
    (ctx : a.scope.ctx = b.scope.ctx)
    (m : Mode) (k g : String) (j : Nat) :
    let i : Item := ⟨m,.fam k [],some (.intro g j [])⟩
    (a.push ok i).isSome = true ↔ (b.push ok i).isSome = true := by
  dsimp only
  rw [push_iff,push_iff,← a.eq,← b.eq]
  exact ⟨fun h => h.constantAt ctx rfl,fun h => h.constantAt ctx.symm rfl⟩

#print axioms ItemOK.constantAt
#print axioms constant_push

/-- 以前の世界を捕捉しない。族の表と項だけが実行時に残る。 -/
structure Constant where
  sig : Sig
  mode : Mode
  family : String
  ctor : String
  tag : Nat
  valid : ∀ (E : Fams) (T : Scope), T.ctx = [] → sig = E.sig →
    ItemOK E T ⟨mode,.fam family [],some (.intro ctor tag [])⟩

def Module.constant? (a : Module D) : Option Constant := do
  match h : a.items with
  | ⟨m,.fam k [],some (.intro g j [])⟩::is =>
    if c : a.scope.ctx = [] then
      some ⟨D.sig,m,k,g,j,by
        intro E T empty sig
        have b := a.built
        rw [h] at b
        rw [a.eq,h] at c
        cases b with
        | cons _ ok =>
          have nil : (OneContext.scope is).ctx = [] := c
          exact ok.constantAt (nil.trans empty.symm) sig⟩
    else none
  | _ => none

local instance : DecidableEq Expr := UK2.Shared.exprEq
deriving instance DecidableEq for Binder, Field, Row, Family, Decl, Const, Sig

def Constant.use? (c : Constant) (a : Module D) (i : Item) : Option (Module D) := do
  match i with
  | ⟨m,.fam k [],some (.intro g j [])⟩ =>
    if h : c.mode = m ∧ c.family = k ∧ c.ctor = g ∧ c.tag = j ∧
        a.scope.ctx = [] ∧ c.sig = D.sig then
      have ok : ItemOK D a.scope ⟨m,.fam k [],some (.intro g j [])⟩ := by
        rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2.1]
        exact c.valid D _ h.2.2.2.2.1 h.2.2.2.2.2
      let t := Expr.intro g j []
      return ⟨⟨m,.fam k [],some t⟩::a.items,a.scope.put m t,by rw [a.eq]; rfl,
        .cons a.built (a.eq ▸ ok),a.known.put (x := t) (a := .fam k []) (ok.body t rfl).1 ok.type⟩
    else none
  | _ => none

theorem Constant.sound (ok : Ready D.sig) (c : Constant) (a : Module D) (i : Item)
    (h : (c.use? a i).isSome = true) : (a.push ok i).isSome = true := by
  rw [push_iff,← a.eq]
  unfold use? at h
  split at h
  · split at h
    · rename_i e
      rw [← e.1,← e.2.1,← e.2.2.1,← e.2.2.2.1]
      exact c.valid D _ e.2.2.2.2.1 e.2.2.2.2.2
    · contradiction
  · contradiction

#print axioms Constant.sound
end OneContext
