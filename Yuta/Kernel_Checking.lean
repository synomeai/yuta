import Yuta.Kernel_Inversion
import Yuta.Kernel_Given

/-! Syntax-directed checking below normalization. The constructors determine
the conclusions. The caller supplies only the comparison of a child answer
with a formed expected type. -/
namespace Yuta.Decision.Total
-- Only evaluate the continuation after proving its prerequisites.
def both {P Q : Prop} (p : Decidable P) (q : P → Decidable Q) : Decidable (P ∧ Q) := by
  cases p with
  | isFalse bad => exact .isFalse fun h => bad h.1
  | isTrue h =>
    cases q h with
    | isFalse bad => exact .isFalse fun a => bad a.2
    | isTrue b => exact .isTrue ⟨h,b⟩

def allR {α : Type} {P : α → Prop} (test : ∀ a, Decidable (P a)) :
    (xs : List α) → Decidable (∀ a ∈ xs, P a)
  | [] => .isTrue (by simp)
  | a::xs => by
    rw [List.forall_mem_cons]
    exact both (test a) fun _ => allR test xs

end Yuta.Decision.Total

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

variable {d : Sig} {g : Ctx}

/-- A successful inference carries its type, a failed one refutes every type.
Only the type itself survives proof erasure. -/
inductive AnswerFor (J : Expr → Expr → Prop) (t : Expr) where
  | yes (a : Expr) (typed : J t a) (formed : HasSort J a)
  | no (refute : ¬ ∃ a, J t a)

abbrev Answer (d : Sig) (g : Ctx) := AnswerFor (Types d g)

/-- Read the inferred type from the conclusion of a syntax rule.
There is no conversion or second choice of result type at this boundary. -/
@[inline] def Answer.fromRule {t a} (o : Origin d g t a) (formed : TypeOf d g a) :
    Answer d g t := .yes a o.types formed

/-- Supply a decision for the remaining premise of a syntax constructor.
Lean infers the result expression from the constructor. The failure branch
uses the same premise, obtained by inversion of any successful typing. -/
@[inline] def Answer.byRule {t : Expr} {P : Prop} {a : P → Expr}
    (test : Decidable P) (rule : ∀ h, Origin d g t (a h))
    (formed : ∀ h, TypeOf d g (a h)) (required : Has d g t → P) : Answer d g t :=
  match test with
  | .isTrue h => .fromRule (rule h) (formed h)
  | .isFalse bad => .no fun v => bad (required v)

/-- One result for each element. Children are visited once, and what was found
there is read by position. -/
inductive Each {α : Type} (P : α → Type) : List α → Type where
  | nil : Each P []
  | cons : P x → Each P xs → Each P (x::xs)

namespace Each
variable {α β : Type} {P Q : α → Type}

def build : (xs : List α) → (∀ x ∈ xs, P x) → Each P xs
  | [],_ => .nil
  | x::xs,f => .cons (f x (by simp)) (build xs fun y h => f y (List.mem_cons_of_mem x h))

def map (f : ∀ x, P x → Q x) : {xs : List α} → Each P xs → Each Q xs
  | _,.nil => .nil
  | _,.cons p ps => .cons (f _ p) (ps.map f)

/-- Read cached outputs without applying the original transformation again. -/
@[specialize] def outputs (out : ∀ {x}, P x → β) : {xs : List α} → Each P xs → List β
  | _, .nil => []
  | _, .cons p ps => out p :: ps.outputs out

theorem outputs_eq (out : ∀ {x}, P x → β) {f : α → β}
    (eq : ∀ {x} (p : P x), out p = f x) {xs} (ps : Each P xs) :
    ps.outputs out = xs.map f := by
  induction ps with
  | nil => rfl
  | cons p _ ih => rw [outputs,eq p,ih,List.map_cons]

/-- Construct the output indices and their certificates together. Each.cons
stores its tail indices, so recomputing them at each step would be quadratic. -/
@[inline] def reindex {R : β → Type} (out : ∀ {x}, P x → β)
    (cert : ∀ {x} (p : P x), R (out p)) {xs} (ps : Each P xs) : Each R (ps.outputs out) :=
  let ⟨ys,cs⟩ := go ps
  ys.property ▸ cs
where
  @[specialize] go : {xs : List α} → (ps : Each P xs) →
      Σ ys : {ys // ys = ps.outputs out}, Each R ys.val
    | _, .nil => ⟨⟨[],rfl⟩,.nil⟩
    | _, .cons p ps =>
      let ⟨ys,cs⟩ := go ps
      ⟨⟨out p :: ys.val,congrArg (out p :: ·) ys.property⟩,.cons (cert p) cs⟩

/-- The results for arms, next to their rows and routes. -/
def arms : (rs : List β) → (p : List γ) → {xs : List α} → Each P xs →
    Each (fun z : β × γ × α => P z.2.2) (rs.zip (p.zip xs))
  | [],_,_,_ => .nil
  | _::_,[],_,_ => .nil
  | _::_,_::_,_,.nil => .nil
  | _::rs,_::p,_,.cons x xs => .cons x (arms rs p xs)
end Each

/-- The two calls ask the same question. A consumer that already has
the normal form of its left operand may reuse it. -/
class Conversion where
  test : ∀ a b, SN a → SN b → Decidable (Join a b)
  settled : ∀ a b, SN a → SN b → Compute.settled a = true → Decidable (Join a b)
    := fun a b x y _ => test a b x y

instance : Subsingleton Conversion where
  allEq := by
    rintro ⟨p,q⟩ ⟨r,s⟩
    congr 1 <;> apply Subsingleton.elim

section
variable {ρ : Resolution}
  (sn : ∀ {a}, HasSort (TypesWith ρ d g) a → SN a)
  (unique : ∀ {x a b}, TypesWith ρ d g x a → TypesWith ρ d g x b → Join a b)

/-- Only the comparison survives erasure. The two laws are local to the
current context, with no assumption on the implementation of resolution. -/
@[inline] def AnswerFor.against [Conversion] {x a} (u : HasSort (TypesWith ρ d g) a)
    (r : AnswerFor (TypesWith ρ d g) x) : Decidable (TypesWith ρ d g x a) := by
  cases r with
  | no n => exact .isFalse fun j => n ⟨_,j⟩
  | yes t j v => exact @decidable_of_iff _ _ ⟨j.conv,unique j⟩ (Conversion.test t a (sn v) (sn u))

/-- The cons constructor and the telescope determine the next expected type. -/
@[specialize cv] def args [cv : Conversion] :
    (seen : List Expr) → (bs : Ctx) → TelescopeFor (TypesWith ρ d g) seen bs →
    (xs : List Expr) → Each (AnswerFor (TypesWith ρ d g)) xs → Decidable (InstsWith ρ d g seen bs xs)
  | _,[],_,[],_ => .isTrue .nil
  | _,[],_,_::_,_ | _,_::_,_,[],_ => .isFalse fun h => by cases h
  | seen,b::bs,tel,x::xs,.cons one ask => by
    let test := inline (Yuta.Decision.Total.both (AnswerFor.against sn unique tel.1 one) fun j =>
      args (x::seen) bs (tel.2 x j) xs ask)
    exact @decidable_of_iff _ _ ⟨fun ⟨j,tail⟩ => .cons j tail,
      fun h => by cases h with | cons j tail => exact ⟨j,tail⟩⟩ test

end

theorem idle_iff {n t} : idle n t = true ↔ Idle n t := by
  induction n generalizing t with
  | zero => simp [idle]; exact .zero
  | succ n ih =>
    constructor
    · intro h
      cases t <;> simp only [idle,Bool.and_eq_true,beq_iff_eq] at h <;> try contradiction
      rw [← h.1]; exact .succ (ih.mp h.2)
    · intro h
      cases h with
      | succ h => simp only [idle,dropOne,beq_self_eq_true,Bool.true_and]; exact ih.mpr h

-- These abbreviations were compiled before given_eq.
def Decl.motiveFast (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  givenFast .many [] (f.shape.indices.take f.params) ps (Yuta.Term.subst ps.reverse (motiveTy k f l))
def Decl.armFast (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  givenFast .once [] (f.shape.indices.take f.params) ps (s.expected k j r m)

@[csimp] theorem Decl.motive_eq : @Decl.motive = @Decl.motiveFast := by
  funext f k ps l
  unfold Decl.motive Decl.motiveFast
  rw [given_eq]

@[csimp] theorem Decl.arm_eq : @Decl.arm = @Decl.armFast := by
  funext f k ps s j r m
  unfold Decl.arm Branch.armType Decl.armFast
  rw [given_eq]

instance idleR (n : Nat) (t : Expr) : Decidable (Idle n t) := decidable_of_iff _ idle_iff

variable (sn : ∀ {a}, TypeOf d g a → SN a)
  (unique : ∀ {x a b}, Types d g x a → Types d g x b → Join a b)

@[specialize cv] def methods [cv : Conversion] (schema : Schema d) (w : Formed d g) {k f m l ps} (found : d.find k = some f)
    (params : Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps) (mot : Types d g m (f.motive k ps l)) :
    (cs : Yuta.Metatheory.Cases) → (∀ r i bits a, ((r,i),bits,a) ∈ cs → f.shape.rows[i]? = some r) →
    Each (fun z => Answer d g z.2.2) cs → Decidable (Arms d g f.params (f.shape.indices.take f.params) k ps m cs)
  | [],_,_ => .isTrue .empty
  | ((r,i),bits,a)::cs,rows,.cons one ask => by
    cases h : branchScope f.params k ps r bits m with
    | error _ => exact .isFalse fun e => by cases e with | branch eq _ _ _ => rw [h] at eq; contradiction
    | ok s =>
      have atRow := rows r i bits a (by simp)
      let test := inline (Yuta.Decision.Total.both (idleR f.params a) fun _ =>
        inline (Yuta.Decision.Total.both
          (AnswerFor.against sn unique (schema.arm g k f w found ps params m l mot r i atRow bits s h) one)
          fun _ => methods schema w found params mot cs
            (fun r i b a e => rows r i b a (List.mem_cons_of_mem _ e)) ask))
      exact @decidable_of_iff _ _ ⟨fun ⟨id,j,tail⟩ => .branch h id j tail,fun e => by
        cases e with
        | branch eq id j tail => cases eq.symm.trans h; exact ⟨id,j,tail⟩⟩ test

def globalAnswer (schema : Schema d) (k : String) : Answer d g (.global k) := by
  cases h : d.hole? k with
  | none => exact .no fun j => by obtain ⟨_,o⟩ := Has.origin j; cases o with | global e => cases h.symm.trans e
  | some c => exact .fromRule (.global h) (schema.consts g k c h)

/-- The family or row selected by typing is also the one used for charging
and emission. Consumers never need a second lookup. -/
@[inline] def familyWith [Conversion] {R : Type} (schema : Schema d)
    (k : String) (xs : List Expr) (ask : Each (Answer d g) xs)
    (no : (¬ Has d g (.fam k xs)) → R)
    (next : ∀ f, d.find k = some f → Answer d g (.fam k xs) → R)
    (result : {o // d.find k = o} := ⟨_,rfl⟩) : R :=
  match result with
  | ⟨none,e⟩ => no fun j => by obtain ⟨_,o⟩ := Has.origin j; cases o with | fam h => rw [e] at h; contradiction
  | ⟨some f,e⟩ => next f e (.byRule (args sn unique [] _ (schema.indices g k f e) xs ask)
      (fun j => .fam e j) (fun _ => ⟨_,.univ⟩) (fun h => Types.args e h.choose_spec))

@[inline] def constructorWith [Conversion] {R : Type} (schema : Schema d)
    (k : String) (i : Nat) (xs : List Expr) (ask : Each (Answer d g) xs)
    (no : (¬ Has d g (.intro k i xs)) → R)
    (next : ∀ f, d.find k = some f → ∀ r, f.shape.rows[i]? = some r → Answer d g (.intro k i xs) → R)
    (result : {o // d.find k = o} := ⟨_,rfl⟩) : R :=
  match result with
  | ⟨none,e⟩ => no fun j => by obtain ⟨_,o⟩ := Has.origin j; cases o with | intro h => rw [e] at h; contradiction
  | ⟨some f,e⟩ =>
    match row : f.shape.rows[i]? with
    | none => no fun j => by obtain ⟨_,o⟩ := Has.origin j; cases o with | intro h r => cases e.symm.trans h; rw [row] at r; contradiction
    | some r =>
      have mem := List.mem_of_getElem? row
      next f e r row (.byRule (args sn unique [] _ (schema.fields g k f e r mem) xs ask)
        (fun j => .intro e row j) (schema.result g k f e r mem xs) (by
          intro j; obtain ⟨_,o⟩ := Has.origin j
          cases o with | intro h s a => cases e.symm.trans h; cases row.symm.trans s; exact a))

end Yuta.Typing
