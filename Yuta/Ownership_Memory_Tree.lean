import Yuta.Ownership_Memory_Unique

/-! Erased syntax. The source lambda is retained as provenance only.
Its annotation and source body generate no instructions. -/
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory
open YutaUsage (Calls)

mutual
inductive Tree where
  | var (i : Nat)
  | imm
  | fn (k : Calls) (m : YutaUsage.Grant) (A source : Expr) (body : Tree)
  | call (f : Tree) (args : Trees)
  | pair (b c : YutaUsage.Grant) (args : Trees)
  | node (key : String) (tag : Nat) (ms : List YutaUsage.Grant) (args : Trees)
  | split (b c : YutaUsage.Grant) (x body : Tree)
  | dispatch (key : String) (x : Tree) (arms : Methods)
inductive Trees where
  | nil
  | cons (x : Tree) (xs : Trees)
inductive Methods where
  | nil
  | cons (ms : List YutaUsage.Grant) (bits : List Bool) (arm : Tree) (rest : Methods)
end

mutual
def Tree.lower : Tree → Frag
  | .var i => .var i
  | .imm => .imm
  | .fn _ m _ _ t => .fn m t.lower
  | .call f xs => .call f.lower xs.lower
  | .pair b c xs => .make (.pack b c) xs.lower
  | .node k j ms xs => .make (.intro k j ms) xs.lower
  | .split b c x t => .split b c x.lower t.lower
  | .dispatch k x arms => .dispatch k x.lower arms.lower
def Trees.lower : Trees → List Frag
  | .nil => []
  | .cons x xs => x.lower :: xs.lower
def Methods.lower : Methods → List Frag.Arm
  | .nil => []
  | .cons ms bits arm rest => ⟨ms,bits,arm.lower⟩ :: rest.lower
end

mutual
def Tree.reads : Tree → Nat → Bool
  | .var j,i => i == j
  | .imm,_ => false
  | .fn _ _ _ _ t,i => t.reads (i+1)
  | .call f xs,i => f.reads i || xs.reads i
  | .pair _ _ xs,i | .node _ _ _ xs,i => xs.reads i
  | .split _ _ x t,i => x.reads i || t.reads (i+2)
  | .dispatch _ x arms,i => x.reads i || arms.reads i
def Trees.reads : Trees → Nat → Bool
  | .nil,_ => false
  | .cons x xs,i => x.reads i || xs.reads i
def Methods.reads : Methods → Nat → Bool
  | .nil,_ => false
  | .cons _ _ arm rest,i => arm.reads i || rest.reads i
end

open Yuta.Typing
mutual
inductive TreeAt (d : Column) : Ctx → Expr → Tree → Prop where
  | var : TreeAt d g (.var i) (.var i)
  | univ : TreeAt d g (.univ l) .imm
  | fam : TreeAt d g (.fam k xs) .imm
  | pi : TreeAt d g (.pi k b a t) .imm
  | sigma : TreeAt d g (.sigma b c a t) .imm
  | lam : TreeAt d (⟨b,d.view.act a⟩::g) t e → TreeAt d g (.lam k b a t) (.fn k b a t e)
  | app : Types d.sig g (d.view.act f) ty → Join ty (.pi k b a t) →
      TreeAt d g f z → ArgsOf d g [b] [x] es → TreeAt d g (.app f x) (.call z es)
  | pack : Join (d.view.act a) (.sigma b c l r) → ArgsOf d g [b,c] [x,y] es →
      TreeAt d g (.pack a x y) (.pair b c es)
  | split : Types d.sig g (d.view.act x) ty → Join ty (.sigma b c a e) →
      TreeAt d g x z → TreeAt d (⟨c,e⟩::⟨b,a⟩::g) t w →
      TreeAt d g (.split x m t) (.split b c z w)
  | intro : d.sig.find k = some f → f.shape.rows[j]? = some r →
      ArgsOf d g ((r.fields.map (Field.binding k)).map Binder.mode) xs es →
      TreeAt d g (.intro k j xs) (.node k j ((r.fields.map (Field.binding k)).map Binder.mode) es)
  | elim {p : Routes} {bs : List Expr} {methods : Methods} : d.sig.find k = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      TreeAt d g x z → MethodsOf d g k (f.shape.rows.zipIdx.zip (p.zip bs)) methods →
      TreeAt d g (.elim k p m bs x) (.dispatch k z methods)
inductive ArgsOf (d : Column) : Ctx → List YutaUsage.Grant → List Expr → Trees → Prop where
  | nil : ArgsOf d g [] [] .nil
  | skip : b.live = false → ArgsOf d g bs xs es → ArgsOf d g (b::bs) (x::xs) es
  | keep : b.live = true → TreeAt d g x e → ArgsOf d g bs xs es →
      ArgsOf d g (b::bs) (x::xs) (.cons e es)
inductive MethodsOf (d : Column) : Ctx → String → Cases → Methods → Prop where
  | empty : MethodsOf d g k [] .nil
  | cons : TreeAt d g t e → MethodsOf d g k rest es →
      MethodsOf d g k (((r,j),bits,t)::rest)
        (.cons ((r.fields.map (Field.binding k)).map Binder.mode) bits e es)
end

def TreeOf (s : Yuta.Typing.Sig) (t : Expr) (r : Tree) := TreeAt (flat s) [] t r

end Yuta.Memory
