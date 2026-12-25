import research.B52.Resource
import YutaLang.Rows

/- Experimental successor to B51. Reuses its scoped structural lemmas.
   The number of methods and fields follows from the immutable key. -/
namespace B53
open YutaUsage (Mode Calls)
open YutaRun.Direct (Decl Tag row Field)
structure Key where
  slot : Nat
  decl : Decl
  deriving DecidableEq

abbrev Routes := List (List Bool)
def policy (k : Key) (p : Routes) : B52.Policy k.decl :=
  fun j i => ((p[j.val]?.getD [])[i]?).getD false
def ops (k : Key) (p : Routes) (j : Tag k.decl) := B52.plan (policy k p) j
abbrev Pos (k : Key) (j : Tag k.decl) := Fin (row k.decl j).length
def route (k : Key) (p : Routes) (j : Tag k.decl) (i : Pos k j) :=
  (ops k p j)[i.val]?.getD B52.Op.keep

inductive Term : Nat → Type where
  | univ (level : Nat) : Term n
  | var (i : Fin n) : Term n
  | pi (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | lam (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | app (fn arg : Term n) : Term n

  | sigma (first second : Mode) (A : Term n) (B : Term (n+1)) : Term n
  | pack (annotation x y : Term n) : Term n
  | split (value : Term n) (motive : Term (n+1)) (body : Term (n+2)) : Term n
  | ref (k : Key) : Term n
  | node (k : Key) (j : Tag k.decl) (xs : Pos k j → Term n) : Term n
  | elim (k : Key) (p : Routes) (M : Term n) (arms : Tag k.decl → Term n) (x : Term n) : Term n

def feed (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (arms : Tag k.decl → Term n) (xs : Pos k j → Term n) (f : Term n) :
    List (Pos k j) → Term n
  | [] => f
  | i::is =>
    let g := f.app (xs i)
    let next := if route k p j i == .down then g.app (.elim k p M arms (xs i)) else g
    feed k p j M arms xs next is

def step (k : Key) (p : Routes) (j : Tag k.decl) (M : Term n)
    (arms : Tag k.decl → Term n) (xs : Pos k j → Term n) :=
  feed k p j M arms xs (arms j) (List.finRange _)

abbrev Ren (n m : Nat) := Fin n → Fin m
abbrev Sub (n m : Nat) := Fin n → Term m
variable {n m p : Nat}

def up (ρ : Ren n m) : Ren (n+1) (m+1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

private def upFast {n m} (ρ : Ren n m) (i : Fin (n+1)) : Fin (m+1) :=
  if h : i.val = 0 then 0 else (ρ ⟨i.val-1,by omega⟩).succ

@[csimp] private theorem upFast_eq : @up = @upFast := by
  funext n m r i
  cases i using Fin.cases <;> rfl

def ren {n m : Nat} (ρ : Ren n m) : Term n → Term m
  | .univ l => .univ l
  | .var i => .var (ρ i)
  | .pi k b a t => .pi k b (ren ρ a) (ren (up ρ) t)
  | .lam k b a t => .lam k b (ren ρ a) (ren (up ρ) t)
  | .app f x => .app (ren ρ f) (ren ρ x)
  | .sigma b c A B => .sigma b c (ren ρ A) (ren (up ρ) B)
  | .pack S x y => .pack (ren ρ S) (ren ρ x) (ren ρ y)
  | .split r M t => .split (ren ρ r) (ren (up ρ) M) (ren (up (up ρ)) t)
  | .ref k => .ref k
  | .node k j xs => .node k j (fun i => ren ρ (xs i))
  | .elim k p M arms x => .elim k p (ren ρ M) (fun j => ren ρ (arms j)) (ren ρ x)

def wk (a : Term n) : Term (n+1) := ren Fin.succ a

def under (σ : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => wk (σ i))

private def underFast {n m} (σ : Sub n m) (i : Fin (n+1)) : Term (m+1) :=
  if h : i.val = 0 then .var 0 else wk (σ ⟨i.val-1,by omega⟩)

@[csimp] private theorem underFast_eq : @under = @underFast := by
  funext n m s i
  cases i using Fin.cases <;> rfl

def sub {n m : Nat} (σ : Sub n m) : Term n → Term m
  | .univ l => .univ l
  | .var i => σ i
  | .pi k b a t => .pi k b (sub σ a) (sub (under σ) t)
  | .lam k b a t => .lam k b (sub σ a) (sub (under σ) t)
  | .app f x => .app (sub σ f) (sub σ x)
  | .sigma b c A B => .sigma b c (sub σ A) (sub (under σ) B)
  | .pack S x y => .pack (sub σ S) (sub σ x) (sub σ y)
  | .split r M t => .split (sub σ r) (sub (under σ) M) (sub (under (under σ)) t)
  | .ref k => .ref k
  | .node k j xs => .node k j (fun i => sub σ (xs i))
  | .elim k p M arms x => .elim k p (sub σ M) (fun j => sub σ (arms j)) (sub σ x)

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

theorem ren_wk (ρ : Ren n m) (a : Term n) :
    ren (up ρ) (wk a) = wk (ren ρ a) := by
  unfold wk; rw [ren_ren,ren_ren]; rfl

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

theorem ren_inst (ρ : Ren n m) (t : Term (n+1)) (a : Term n) :
    ren ρ (inst t a) = inst (ren (up ρ) t) (ren ρ a) := by
  unfold inst; rw [ren_sub,sub_ren]
  apply congrArg (fun f => sub f t)
  funext i; cases i using Fin.cases <;> rfl

/-- Renaming is the variable-only case of simultaneous substitution. -/
theorem sub_var_ren (ρ : Ren n m) (t : Term n) :
    sub (Term.var ∘ ρ) t = ren ρ t := by
  rw [← sub_ren Term.var ρ t, sub_id]

theorem ren_unpack (ρ : Ren n m) (t : Term (n+2)) (x y : Term n) :
    ren ρ (unpack t x y) = unpack (ren (up (up ρ)) t) (ren ρ x) (ren ρ y) := by
  unfold unpack
  rw [ren_sub, sub_ren]
  apply congrArg (fun s => sub s t)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem ren_step (ρ : Ren n m) (k : Key) (p : Routes) (j : Tag k.decl)
    (M : Term n) (arms : Tag k.decl → Term n) (xs : Pos k j → Term n) :
    ren ρ (step k p j M arms xs) =
      step k p j (ren ρ M) (fun i => ren ρ (arms i)) (fun i => ren ρ (xs i)) := by
  simp only [step]
  generalize arms j = g
  generalize List.finRange (row k.decl j).length = is
  induction is generalizing g with
  | nil => rfl
  | cons i is ih =>
    simp only [feed]
    split <;> exact ih _

theorem sub_step (σ : Sub n m) (k : Key) (p : Routes) (j : Tag k.decl)
    (M : Term n) (arms : Tag k.decl → Term n) (xs : Pos k j → Term n) :
    sub σ (step k p j M arms xs) =
      step k p j (sub σ M) (fun i => sub σ (arms i)) (fun i => sub σ (xs i)) := by
  simp only [step]
  generalize arms j = g
  generalize List.finRange (row k.decl j).length = is
  induction is generalizing g with
  | nil => rfl
  | cons i is ih =>
    simp only [feed]
    split <;> exact ih _

end B53

namespace B53
private def funEq {m n} (x y : Fin m → Term n)
    (dec : ∀ i, Decidable (x i = y i)) : Decidable (x = y) :=
  decidable_of_iff (∀ i, x i = y i) ⟨funext, fun h i => congrFun h i⟩

def termEq {n} (a b : Term n) : Decidable (a = b) :=
  match a with
  | .univ i => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    simp only [Term.univ.injEq]; infer_instance
  | .var i => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    simp only [Term.var.injEq]; infer_instance
  | .ref k => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    simp only [Term.ref.injEq]; infer_instance
  | .pi _ _ x y => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2
    letI := termEq x x2
    letI := termEq y y2
    simp only [Term.pi.injEq]; infer_instance
  | .lam _ _ x y => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2
    letI := termEq x x2
    letI := termEq y y2
    simp only [Term.lam.injEq]; infer_instance
  | .sigma _ _ x y => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2
    letI := termEq x x2
    letI := termEq y y2
    simp only [Term.sigma.injEq]; infer_instance
  | .app x y => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2
    letI := termEq x x2
    letI := termEq y y2
    simp only [Term.app.injEq]; infer_instance
  | .pack x y z => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2 z2
    letI := termEq x x2
    letI := termEq y y2
    letI := termEq z z2
    simp only [Term.pack.injEq]; infer_instance
  | .split x y z => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i x2 y2 z2
    letI := termEq x x2
    letI := termEq y y2
    letI := termEq z z2
    simp only [Term.split.injEq]; infer_instance
  | .node k j xs => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i k' j' ys
    by_cases h : k = k'
    · subst k'
      by_cases e : j = j'
      · subst j'
        letI := funEq xs ys (fun i => termEq (xs i) (ys i))
        simp only [Term.node.injEq,heq_eq_eq,true_and]; infer_instance
      · exact isFalse (by intro z; cases z; contradiction)
    · exact isFalse (by intro z; cases z; contradiction)
  | .elim k p M f x => by
    cases b <;> try (apply isFalse; intro e; cases e; done)
    rename_i k' q N g y
    by_cases h : k = k'
    · subst k'
      letI := funEq f g (fun i => termEq (f i) (g i))
      letI := termEq M N
      letI := termEq x y
      simp only [Term.elim.injEq,heq_eq_eq,true_and]; infer_instance
    · exact isFalse (by intro z; cases z; contradiction)
termination_by structural a
instance : DecidableEq (Term n) := termEq
end B53

namespace B53
open YutaRun.Direct (Tag)
def bits (os : List B52.Op) := os.map (· == .down)
def canonical (k : Key) (p : Routes) : Routes :=
  List.ofFn fun j : Tag k.decl => bits (ops k p j)

theorem decode (os : List B52.Op) :
    B52.schedule (fun i => ((bits os)[i]?).getD false) (os.map B52.Op.field) = os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    cases o <;> exact congrArg (List.cons _) ih

theorem canonical_ops (k : Key) (p : Routes) (j : Tag k.decl) :
    ops k (canonical k p) j = ops k p j := by
  change B52.schedule (policy k (canonical k p) j) _ = _
  have e : policy k (canonical k p) j = fun i => ((bits (ops k p j))[i]?).getD false := by
    funext i
    simp [policy,canonical,j.isLt]
  rw [e,← B52.original (policy k p) j]
  exact decode _

theorem canonical_iff (k : Key) (p q : Routes) :
    canonical k p = canonical k q ↔ ∀ j, ops k p j = ops k q j := by
  constructor
  · intro h j
    rw [← canonical_ops k p j,h,canonical_ops]
  · intro h
    simp only [canonical,h]
end B53
