import K98

namespace Yuta.F4
open K7 K98 Mixed

-- Γ is the fixed prefix. Only the suffix is open; its types can see
-- the prefix and earlier requirements. No new Term constructor.
inductive Suffix (base : Ctx n) : {m : Nat} → Ctx m → Type where
  | empty : Suffix base base
  | more : Suffix base Δ → Has Δ A (.univ j) → Suffix base (.bind Δ u A)

variable {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx k}

structure Draft (Γ : Ctx n) (Δ : Ctx m) where
  needs : Suffix Γ Δ
  term : Term m
  target : Term m
  typed : Has Δ term target

-- Restrict replacements to the suffix. Even a type-correct substitution
-- is not allowed to silently rebind an existing import.
def embed : {m : Nat} → {Δ : Ctx m} → Suffix Γ Δ → Ren n m
  | _,_,.empty => id
  | _,_,.more d _ => Fin.succ ∘ embed d

def Fixed (a : Suffix Γ Δ) (b : Suffix Γ Θ) (σ : Sub m k) :=
  ∀ i, σ (embed a i) = .var (embed b i)

def fill (p : Draft Γ Δ) (rest : Suffix Γ Θ) (σ : Sub m k)
    (typed : Images Δ Θ σ) (_fixed : Fixed p.needs rest σ) : Draft Γ Θ :=
  ⟨rest,sub σ p.term,sub σ p.target,p.typed.subst typed⟩

-- Specialize an implementation while leaving a dependent proof binder open.
variable {A x y : Term n} {B : Term (n+1)} {b c : Mode}

theorem residual {t T : Term (n+2)}
    (body : Has (.bind (.bind Γ b A) c B) t T) (a : Has Γ x A) :
    Has (.bind Γ c (inst B x)) (sub (under (single x)) t)
      (sub (under (single x)) T) :=
  body.subst ((plug a).lifted c B)

theorem stages (t : Term (n+2)) (x y : Term n) :
    inst (sub (under (single x)) t) y = unpack t x y := by
  unfold inst unpack
  rw [sub_sub]
  have eq : sub (single y) ∘ under (single x) = both x y := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact inst_wk _ _
  rw [eq]

-- A partial decision can reject a prefix on its upper bound only.
-- Absence of a contradiction is not evidence that the residual is inhabited.
theorem prune {l : Summary n} (over : room Γ l = false) :
    ∀ r, fits Γ l r = false := by
  intro r
  cases h : fits Γ l r with
  | false => rfl
  | true => have ok := upperNecessary h; rw [over] at ok; contradiction

namespace Sample
def fnTy : Term n := .pi .many .linear (.univ 0) (.univ 0)
def fam := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse fnTy (.univ 0))
def ops := Ctx.bind (.bind fam .reuse fnTy) .reuse fnTy
def base := Ctx.bind ops .erased (.app (.var 2) (.var 1))
def goal : PairGoal 4 := ⟨.linear,.erased,fnTy,.app (.var 4) (.var 0)⟩
def openCtx := Ctx.bind (.bind base goal.b goal.A) goal.c goal.B
def term := rebuilt goal.ty
def draft : Draft base openCtx :=
  ⟨.more (.more .empty (j := 1) (sound rfl)) (j := 0) (sound rfl),
    term,wk (wk goal.ty),sound rfl⟩

def impl : Term 4 := .var 2
def witness : Term 4 := .var 0
def pending := Ctx.bind base goal.c (inst goal.B impl)
def rest : Suffix base pending := .more .empty (j := 0) (sound rfl)
def partialDraft : Draft base pending :=
  fill draft rest (under (single impl))
    ((plug (show Has base impl goal.A from sound rfl)).lifted _ _) (by intro i; rfl)
def done : Draft base base :=
  fill partialDraft .empty (single witness) (plug (sound rfl)) (by intro i; rfl)

-- All ambient resources still count at finalization.
#guard (checkWith exactView base done.term).isSome
example : compile 12 base done.term = some (.pack (some (.var 1)) none) := rfl
#guard (probe base (goal.right (.var 1)) witness).isNone
#guard (probe base (goal.right impl) witness).isSome
#guard (checkWith exactView base impl).isNone
end Sample
end Yuta.F4

namespace Yuta.F4
open K7
variable {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx k} {Λ : Ctx l}
  {a : Suffix Γ Δ} {b : Suffix Γ Θ} {c : Suffix Γ Λ}
  {σ : Sub m k} {τ : Sub k l}

theorem Fixed.comp (f : Fixed a b σ) (g : Fixed b c τ) :
    Fixed a c (sub τ ∘ σ) := by
  intro i
  rw [Function.comp_apply,f i]
  exact g i

theorem fillComp (p : Draft Γ Δ) (f : Images Δ Θ σ) (g : Images Θ Λ τ)
    (u : Fixed p.needs b σ) (v : Fixed b c τ) :
    fill (fill p b σ f u) c τ g v = fill p c (sub τ ∘ σ) (f.comp g) (u.comp v) := by
  simp only [fill,sub_sub]

end Yuta.F4
