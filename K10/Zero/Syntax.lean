import K10.PhaseBudget

/- Independent specialization of K7.Binding, Context, Infer and Check.
   Both Π and Σ carry an Edge; the conversion relation never drops it. -/
namespace Yuta.K10.Z
abbrev Calls := K7.Calls
abbrev Mode := UseTree.Edge
abbrev Env (n : Nat) := Fin n → Mode
def extendEnv (b : Mode) (g : Env n) : Env (n+1) := Fin.cases b g

inductive Term : Nat → Type where
  | univ (level : Nat) : Term n
  | var (i : Fin n) : Term n
  | pi (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | lam (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | app (fn arg : Term n) : Term n

  | sigma (first second : Mode) (A : Term n) (B : Term (n+1)) : Term n
  | pack (annotation x y : Term n) : Term n
  | split (value : Term n) (motive : Term (n+1)) (body : Term (n+2)) : Term n

abbrev Ren (n m : Nat) := Fin n → Fin m
abbrev Sub (n m : Nat) := Fin n → Term m
variable {n m p : Nat}

def up (ρ : Ren n m) : Ren (n+1) (m+1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

def ren {n m : Nat} (ρ : Ren n m) : Term n → Term m
  | .univ l => .univ l
  | .var i => .var (ρ i)
  | .pi k b a t => .pi k b (ren ρ a) (ren (up ρ) t)
  | .lam k b a t => .lam k b (ren ρ a) (ren (up ρ) t)
  | .app f x => .app (ren ρ f) (ren ρ x)
  | .sigma b c A B => .sigma b c (ren ρ A) (ren (up ρ) B)
  | .pack S x y => .pack (ren ρ S) (ren ρ x) (ren ρ y)
  | .split r M t => .split (ren ρ r) (ren (up ρ) M) (ren (up (up ρ)) t)

def wk (a : Term n) : Term (n+1) := ren Fin.succ a

def under (σ : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => wk (σ i))

def sub {n m : Nat} (σ : Sub n m) : Term n → Term m
  | .univ l => .univ l
  | .var i => σ i
  | .pi k b a t => .pi k b (sub σ a) (sub (under σ) t)
  | .lam k b a t => .lam k b (sub σ a) (sub (under σ) t)
  | .app f x => .app (sub σ f) (sub σ x)
  | .sigma b c A B => .sigma b c (sub σ A) (sub (under σ) B)
  | .pack S x y => .pack (sub σ S) (sub σ x) (sub σ y)
  | .split r M t => .split (sub σ r) (sub (under σ) M) (sub (under (under σ)) t)

def single (a : Term n) : Sub (n+1) n := Fin.cases a Term.var
def inst (t : Term (n+1)) (a : Term n) := sub (single a) t

theorem up_id : up (id : Ren n n) = id := by
  funext i; cases i using Fin.cases <;> rfl

theorem up_comp (θ : Ren m p) (ρ : Ren n m) :
    up θ ∘ up ρ = up (θ ∘ ρ) := by
  funext i; cases i using Fin.cases <;> rfl

@[simp] theorem ren_id (a : Term n) : ren id a = a := by
  induction a <;> simp [ren,up_id, *]

theorem ren_ren (θ : Ren m p) (ρ : Ren n m) (a : Term n) :
    ren θ (ren ρ a) = ren (θ ∘ ρ) a := by
  induction a generalizing m p <;> simp [ren, *,up_comp]

theorem under_var : under (Term.var : Sub n n) = Term.var := by
  funext i; cases i using Fin.cases <;> rfl

@[simp] theorem sub_id (a : Term n) : sub Term.var a = a := by
  induction a <;> simp [sub,under_var, *]

theorem sub_ren (σ : Sub m p) (ρ : Ren n m) (a : Term n) :
    sub σ (ren ρ a) = sub (σ ∘ ρ) a := by
  have law {i j k} (s : Sub j k) (r : Ren i j) : under s ∘ up r = under (s ∘ r) := by
    funext x; cases x using Fin.cases <;> rfl
  induction a generalizing m p <;> simp [ren,sub, *]

theorem ren_sub (θ : Ren m p) (σ : Sub n m) (a : Term n) :
    ren θ (sub σ a) = sub (ren θ ∘ σ) a := by
  have law {i j k} (r : Ren j k) (s : Sub i j) :
      ren (up r) ∘ under s = under (ren r ∘ s) := by
    funext x
    cases x using Fin.cases with
    | zero => rfl
    | succ x =>
      change ren (up r) (wk (s x)) = wk (ren r (s x))
      unfold wk
      rw [ren_ren,ren_ren]; rfl
  induction a generalizing m p <;> simp [ren,sub, *]

theorem sub_wk (σ : Sub n m) (a : Term n) :
    sub (under σ) (wk a) = wk (sub σ a) := by
  unfold wk; rw [sub_ren,ren_sub]; rfl

theorem under_comp (τ : Sub m p) (σ : Sub n m) :
    sub (under τ) ∘ under σ = under (sub τ ∘ σ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact sub_wk τ (σ i)

theorem sub_sub (τ : Sub m p) (σ : Sub n m) (a : Term n) :
    sub τ (sub σ a) = sub (sub τ ∘ σ) a := by
  induction a generalizing m p <;> simp [sub, *,under_comp]

@[simp] theorem inst_wk (a x : Term n) : inst (wk a) x = a := by
  unfold inst wk
  rw [sub_ren]
  exact sub_id a

theorem sub_inst (σ : Sub n m) (t : Term (n+1)) (a : Term n) :
    sub σ (inst t a) = inst (sub (under σ) t) (sub σ a) := by
  unfold inst; rw [sub_sub,sub_sub]
  apply congrArg (fun f => sub f t)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (inst_wk (σ i) (sub σ a)).symm

-- The newest variable is y : B(x), then x : A.
def both (x y : Term n) : Sub (n+2) n := Fin.cases y (single x)
def unpack (t : Term (n+2)) (x y : Term n) := sub (both x y) t
def rebuilt (S : Term n) : Term (n+2) := .pack (wk (wk S)) (.var 1) (.var 0)
def expose (S : Term n) (M : Term (n+1)) : Term (n+2) :=
  sub (Fin.cases (rebuilt S) (fun i => .var i.succ.succ)) M

theorem both_wk (x y : Term n) (B : Term (n+1)) :
    unpack (wk B) x y = inst B x := by
  unfold unpack wk inst; rw [sub_ren]; rfl

theorem sub_unpack (σ : Sub n m) (t : Term (n+2)) (x y : Term n) :
    sub σ (unpack t x y) = unpack (sub (under (under σ)) t) (sub σ x) (sub σ y) := by
  unfold unpack; rw [sub_sub,sub_sub]
  apply congrArg (fun s => sub s t)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      change σ k = unpack (wk (wk (σ k))) _ _
      rw [both_wk,inst_wk]

theorem unpack_expose (S x y : Term n) (M : Term (n+1)) :
    unpack (expose S M) x y = inst M (.pack S x y) := by
  unfold unpack expose inst; rw [sub_sub]
  apply congrArg (fun s => sub s M)
  funext i
  cases i using Fin.cases with
  | zero =>
    change Term.pack (unpack (wk (wk S)) x y) x y = _
    rw [both_wk,inst_wk]; rfl
  | succ => rfl

theorem sub_expose (σ : Sub n m) (S : Term n) (M : Term (n+1)) :
    sub (under (under σ)) (expose S M) = expose (sub σ S) (sub (under σ) M) := by
  unfold expose; rw [sub_sub,sub_sub]
  apply congrArg (fun s => sub s M)
  funext i
  cases i using Fin.cases with
  | zero =>
    change Term.pack (sub (under (under σ)) (wk (wk S))) (.var 1) (.var 0) = _
    rw [sub_wk,sub_wk]; rfl
  | succ j =>
    change wk (wk (σ j)) = sub _ (wk (σ j))
    unfold wk
    rw [sub_ren,ren_ren]
    change _ = sub (ren (Fin.succ ∘ Fin.succ) ∘ Term.var) (σ j)
    rw [← ren_sub,sub_id]

end Yuta.K10.Z
namespace Yuta.K10.Z
-- Each declaration can mention exactly the preceding slots.
inductive Ctx : Nat → Type where
  | nil : Ctx 0
  | bind (Γ : Ctx n) (b : Mode) (A : Term n) : Ctx (n+1)

variable {n m p : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx p}

def modes : {n : Nat} → Ctx n → Env n
  | _, .nil => Fin.elim0
  | _, .bind g b _ => extendEnv b (modes g)

-- Results live in the entire context, including the declaration itself.
def lookup : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => Fin.cases (wk a) (wk ∘ lookup g)

-- Fin.cases uses induction. In a strict executable it can evaluate earlier
-- indices recursively even though only the immediate predecessor is needed.
def slot {α : Type} (z : α) (s : Fin n → α) : Fin (n+1) → α
  | ⟨0,_⟩ => z
  | ⟨i+1,h⟩ => s ⟨i,Nat.lt_of_succ_lt_succ h⟩

def directModes : {n : Nat} → Ctx n → Env n
  | _, .nil => Fin.elim0
  | _, .bind g b _ => slot b (directModes g)

def directLookup : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => slot (wk a) (wk ∘ directLookup g)

@[csimp] theorem modes_direct : @modes = @directModes := by
  funext n g
  induction g with
  | nil => rfl
  | bind g b a ih =>
    rw [modes,directModes,ih]
    funext i; cases i using Fin.cases <;> rfl

@[csimp] theorem lookup_direct : @lookup = @directLookup := by
  funext n g
  induction g with
  | nil => rfl
  | bind g b a ih =>
    rw [lookup,directLookup,ih]
    funext i; cases i using Fin.cases <;> rfl

structure Preserves (Γ : Ctx n) (Δ : Ctx m) (ρ : Ren n m) : Prop where
  mode : ∀ i, modes Δ (ρ i) = modes Γ i
  ty : ∀ i, lookup Δ (ρ i) = ren ρ (lookup Γ i)

theorem Preserves.id (Γ : Ctx n) : Preserves Γ Γ _root_.id :=
  ⟨fun _ => rfl,fun _ => (ren_id _).symm⟩

theorem Preserves.comp {ρ : Ren n m} {θ : Ren m p}
    (a : Preserves Γ Δ ρ) (b : Preserves Δ Θ θ) : Preserves Γ Θ (θ ∘ ρ) :=
  ⟨fun i => (b.mode _).trans (a.mode i),fun i => by
    simp only [Function.comp_apply,b.ty,a.ty,ren_ren]⟩

-- Weakening for lookup does not imply permission to drop a linear slot.
theorem weaken (Γ : Ctx n) (b : Mode) (A : Term n) :
    Preserves Γ (.bind Γ b A) Fin.succ := ⟨fun _ => rfl,fun _ => rfl⟩

theorem ren_wk (ρ : Ren n m) (a : Term n) :
    ren (up ρ) (wk a) = wk (ren ρ a) := by
  unfold wk; rw [ren_ren,ren_ren]; rfl

theorem Preserves.lifted {ρ : Ren n m} (a : Preserves Γ Δ ρ) (b : Mode) (A : Term n) :
    Preserves (.bind Γ b A) (.bind Δ b (ren ρ A)) (up ρ) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact a.mode i
  · intro i
    cases i using Fin.cases with
    | zero => exact (ren_wk ρ A).symm
    | succ i => exact (congrArg wk (a.ty i)).trans (ren_wk ρ _).symm

theorem ren_expose (ρ : Ren n m) (S : Term n) (M : Term (n+1)) :
    ren (up (up ρ)) (expose S M) = expose (ren ρ S) (ren (up ρ) M) := by
  unfold expose; rw [ren_sub,sub_ren]
  apply congrArg (fun s => sub s M)
  funext i
  cases i using Fin.cases with
  | zero =>
    change Term.pack (ren (up (up ρ)) (wk (wk S))) (.var 1) (.var 0) = _
    rw [ren_wk,ren_wk]; rfl
  | succ => rfl

end Yuta.K10.Z
namespace Yuta.K10.Z
deriving instance DecidableEq for Term

abbrev View := {n : Nat} → Term n → Term n
def exactView : View := fun t => t
def inferWith (view : View) {n : Nat} (Γ : Ctx n) : Term n → Option (Term n)
  | .univ i => some (.univ (i+1))
  | .var i => some (lookup Γ i)
  | .pi _ b A B =>
    match view <$> (inferWith view Γ A), view <$> (inferWith view (.bind Γ b A) B) with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .lam k b A t =>
    match view <$> (inferWith view Γ A), inferWith view (.bind Γ b A) t with
    | some (.univ _), some B => some (.pi k b A B)
    | _, _ => none
  | .app f x =>
    match view <$> (inferWith view Γ f), view <$> (inferWith view Γ x) with
    | some (.pi _ _ A B), some C => if C = view A then some (inst B x) else none
    | _, _ => none

  | .sigma b _ A B =>
    match view <$> inferWith view Γ A, view <$> inferWith view (.bind Γ b A) B with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .pack S x y =>
    match view S, view <$> inferWith view Γ S, inferWith view Γ x, inferWith view Γ y with
    | .sigma _ _ A B, some (.univ _), some X, some Y =>
      if view X = view A ∧ view Y = view (inst B x) then some S else none
    | _, _, _, _ => none
  | .split r M t =>
    match view <$> inferWith view Γ r with
    | some (.sigma b c A B) =>
      let S := Term.sigma b c A B
      match view <$> inferWith view (.bind Γ (.pass .linear) S) M,
          inferWith view (.bind (.bind Γ b A) c B) t with
      | some (.univ _), some T => if view T = view (expose S M) then some (inst M r) else none
      | _, _ => none
    | _ => none
-- Fuel is only for type comparison. Never use the reduced program to count uses.
def reduce : {n : Nat} → Nat → Term n → Term n
  | _, 0, t => t
  | _, _+1, .univ i => .univ i
  | _, _+1, .var i => .var i
  | _, f+1, .pi k u A B => .pi k u (reduce f A) (reduce f B)
  | _, f+1, .lam k u A t => .lam k u (reduce f A) (reduce f t)
  | _, f+1, .sigma b c A B => .sigma b c (reduce f A) (reduce f B)
  | _, f+1, .pack S x y => .pack (reduce f S) (reduce f x) (reduce f y)
  | _, f+1, .app g x =>
    match reduce f g with
    | .lam _ _ _ t => reduce f (inst t (reduce f x))
    | h => .app h (reduce f x)
  | _, f+1, .split r M t =>
    match reduce f r with
    | .pack _ x y => reduce f (unpack t x y)
    | z => .split z (reduce f M) (reduce f t)
termination_by structural _ f _ => f

theorem ren_inst (ρ : Ren n m) (t : Term (n+1)) (a : Term n) :
    ren ρ (inst t a) = inst (ren (up ρ) t) (ren ρ a) := by
  unfold inst; rw [ren_sub,sub_ren]
  apply congrArg (fun f => sub f t)
  funext i; cases i using Fin.cases <;> rfl


def unrestricted : Mode → Bool
  | .index => true
  | .pass b => K7.many b

def shareable {n : Nat} : Term n → Bool
  | .univ _ | .pi .many .. => true
  | .sigma b c .. => unrestricted b && unrestricted c
  | _ => false

end Yuta.K10.Z
