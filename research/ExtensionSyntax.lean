import YutaCore.Case

/- B2.2a. Generic *raw* binding substrate. Tags, grouping and binding
   are independent. Arity and meaning still need a checked signature. -/
namespace ExtSyntax
open YutaCore YutaUsage
inductive Tree (O : Type) : Nat → Type where
  | atom (op : O) : Tree O n
  | var (i : Fin n) : Tree O n
  | pair (a b : Tree O n) : Tree O n
  | scope (body : Tree O (n+1)) : Tree O n

namespace Tree
variable {O : Type} {n m k : Nat}
abbrev Images (O : Type) (n m : Nat) := Fin n → Tree O m
def rename {n m} (r : Ren n m) : Tree O n → Tree O m
  | .atom o => .atom o
  | .var i => .var (r i)
  | .pair a b => .pair (rename r a) (rename r b)
  | .scope b => .scope (rename (up r) b)

def lift (s : Images O n m) : Images O (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => rename Fin.succ (s i))

def fill {n m} (s : Images O n m) : Tree O n → Tree O m
  | .atom o => .atom o
  | .var i => s i
  | .pair a b => .pair (fill s a) (fill s b)
  | .scope b => .scope (fill (lift s) b)

theorem rr (r : Ren m k) (s : Ren n m) (x : Tree O n) :
    rename r (rename s x) = rename (r ∘ s) x := by
  induction x generalizing m k <;> simp [rename,up_comp, *]

theorem fr (s : Images O m k) (r : Ren n m) (x : Tree O n) :
    fill s (rename r x) = fill (s ∘ r) x := by
  have h {a b c} (f : Images O b c) (g : Ren a b) : lift f ∘ up g = lift (f ∘ g) := by
    funext i; cases i using Fin.cases <;> rfl
  induction x generalizing m k <;> simp [fill,rename, *]

theorem rf (r : Ren m k) (s : Images O n m) (x : Tree O n) :
    rename r (fill s x) = fill (rename r ∘ s) x := by
  have h {a b c} (g : Ren b c) (f : Images O a b) :
      rename (up g) ∘ lift f = lift (rename g ∘ f) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change rename (up g) (rename Fin.succ (f j)) = rename Fin.succ (rename g (f j))
      rw [rr,rr]; rfl
  induction x generalizing m k <;> simp [fill,rename, *]

theorem ff (s : Images O m k) (u : Images O n m) (x : Tree O n) :
    fill s (fill u x) = fill (fill s ∘ u) x := by
  have h {a b c} (f : Images O b c) (g : Images O a b) :
      fill (lift f) ∘ lift g = lift (fill f ∘ g) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change fill (lift f) (rename Fin.succ (g j)) = rename Fin.succ (fill f (g j))
      rw [fr,rf]; rfl
  induction x generalizing m k <;> simp [fill, *]

theorem unit (x : Tree O n) : fill Tree.var x = x := by
  have h {a} : lift (Tree.var (O := O) (n := a)) = Tree.var := by
    funext i; cases i using Fin.cases <;> rfl
  induction x <;> simp [fill, *]
end Tree

inductive Op (Extra : Type) where
  | univ (i : Nat) | pi (k : Calls) (b : Mode) | lam (k : Calls) (b : Mode)
  | app | sigma (b c : Mode) | pack | split | ext (o : Extra)

variable {n m : Nat} {E : Type}

def encode : {n : Nat} → Term n → Tree (Op E) n
  | _, .univ i => .atom (.univ i)
  | _, .var i => .var i
  | _, .pi k b a t => .pair (.atom (.pi k b)) (.pair (encode a) (.scope (encode t)))
  | _, .lam k b a t => .pair (.atom (.lam k b)) (.pair (encode a) (.scope (encode t)))
  | _, .app f x => .pair (.atom .app) (.pair (encode f) (encode x))
  | _, .sigma b c a t => .pair (.atom (.sigma b c)) (.pair (encode a) (.scope (encode t)))
  | _, .pack s x y => .pair (.atom .pack) (.pair (encode s) (.pair (encode x) (encode y)))
  | _, .split p a t => .pair (.atom .split)
      (.pair (encode p) (.pair (.scope (encode a)) (.scope (.scope (encode t)))))

theorem encodeRen (r : Ren n m) (x : Term n) :
    encode (E := E) (ren r x) = Tree.rename r (encode x) := by
  induction x generalizing m <;> simp [ren,encode,Tree.rename, *]

theorem encodeSub (s : YutaCore.Sub n m) (x : Term n) :
    encode (E := E) (sub s x) = Tree.fill (encode ∘ s) (encode x) := by
  have h {a b} (f : YutaCore.Sub a b) :
      encode (E := E) ∘ under f = Tree.lift (encode ∘ f) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => exact encodeRen Fin.succ (f j)
  induction x generalizing m <;> simp [sub,encode,Tree.fill, *]


theorem faithful (x y : Term n) (e : encode (E := E) x = encode y) : x = y := by
  induction x <;> cases y <;> simp only [encode,Tree.pair.injEq,Tree.scope.injEq,
    Tree.atom.injEq,Tree.var.injEq,reduceCtorEq] at e <;> first | contradiction | grind

-- Embed a variable-width eliminator beneath a new binder. A captured
-- variable and the zero slot of its arm must stay distinct.
def arm (t : Tree (Op Unit) 2) : Tree (Op Unit) 1 :=
  .pair (.atom (.ext ())) (.scope t)
example : Tree.fill (fun _ => .atom (.univ 4))
    (arm (.pair (.var 0) (.var 1))) =
    (.pair (.atom (.ext ())) (.scope (.pair (.var 0) (.atom (.univ 4)))) : Tree (Op Unit) 0) := rfl

end ExtSyntax
