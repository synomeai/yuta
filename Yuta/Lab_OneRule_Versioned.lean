/-! UK-H72 の反例と修正定理に共通の意味論。移行後の検査条件だけを Play の引数にする。 -/
namespace Versioned

/-- `grow j` は、版が進むと構成子が増えてよい公開の型。 -/
inductive Ty (H G : Type) : Type 1 where
  | hole (i : H)
  | data (O : Type)
  | grow (j : G)
  | pair (a b : Ty H G)
  | arrow (a b : Ty H G)

variable {H G : Type}

/-- `F j` は、どれかの版にある `j` の値の全部。構成子は名前、欄、割り当てた数の全部で区別する。 -/
@[reducible] def Ty.on (F : G → Type) (X : H → Type) : Ty H G → Type
  | .hole i => X i
  | .data O => O
  | .grow j => F j
  | .pair a b => a.on F X × b.on F X
  | .arrow a b => a.on F X → b.on F X

/-- 増えてよい型では、古い版にある値どうしの等号。 -/
def Rel {F : G → Type} {X Y : H → Type} (old : ∀ j, F j → Prop) (R : ∀ i, X i → Y i → Prop) :
    (t : Ty H G) → t.on F X → t.on F Y → Prop
  | .hole i => R i
  | .data _ => Eq
  | .grow j => fun x y => x = y ∧ old j x
  | .pair a b => fun x y => Rel old R a x.1 y.1 ∧ Rel old R b x.2 y.2
  | .arrow a b => fun f g => ∀ x y, Rel old R a x y → Rel old R b (f x) (g y)

/-- 隠した型で関係が各点で同値なら、どの型でも同じ値の組が関係する。
関数の引数では逆向きの含意を使う。 -/
theorem Rel.congr {F : G → Type} {X Y : H → Type} {old : ∀ j, F j → Prop}
    {R Q : ∀ i, X i → Y i → Prop} (h : ∀ i x y, R i x y ↔ Q i x y)
    (t : Ty H G) {x y} : Rel old R t x y ↔ Rel old Q t x y := by
  induction t with
  | hole => exact h _ _ _
  | data | grow => exact Iff.rfl
  | pair _ _ l r => exact and_congr l r
  | arrow _ _ arg res =>
    exact ⟨fun f a b p => res.mp (f a b (arg.mpr p)),
           fun f a b p => res.mpr (f a b (arg.mp p))⟩

/-- どれかの版にある、プログラムが使える宣言の全部。 -/
structure Spec (H G : Type) where
  F : G → Type
  Name : Type
  ty : Name → Ty H G

variable {S : Spec H G}

/-- `has` と `knows` は、この版の Spec にある宣言と構成子。`run` の、ない名前での値は使わない。 -/
structure Version (S : Spec H G) where
  X : H → Type
  has : S.Name → Prop
  knows : ∀ j, S.F j → Prop
  run : ∀ c, (S.ty c).on S.F X
  Valid : ∀ i, X i → Prop

inductive Term (S : Spec H G) : List (Ty H G) → Ty H G → Type 1 where
  | here {g a} : Term S (a::g) a
  | there {g a b} (t : Term S g a) : Term S (b::g) a
  | use {g} (c : S.Name) : Term S g (S.ty c)
  | lam {g a b} (t : Term S (a::g) b) : Term S g (.arrow a b)
  | app {g a b} (f : Term S g (.arrow a b)) (x : Term S g a) : Term S g b
  | pack {g a b} (x : Term S g a) (y : Term S g b) : Term S g (.pair a b)
  | fst {g a b} (p : Term S g (.pair a b)) : Term S g a
  | snd {g a b} (p : Term S g (.pair a b)) : Term S g b
  | val {g O} (o : O) : Term S g (.data O)
  | cases {g O a} (x : Term S g (.data O)) (k : O → Term S g a) : Term S g a
  | con {g j} (o : S.F j) : Term S g (.grow j)
  | split {g j a} (x : Term S g (.grow j)) (k : S.F j → Term S g a) : Term S g a

/-- この版で書けるプログラム。増えた構成子の枝は、その版にあるものだけが問題になる。 -/
def Fits (V : Version S) : ∀ {g a}, Term S g a → Prop
  | _,_,.here | _,_,.val _ => True
  | _,_,.there t | _,_,.lam t | _,_,.fst t | _,_,.snd t => Fits V t
  | _,_,.use c => V.has c
  | _,_,.app f x => Fits V f ∧ Fits V x
  | _,_,.pack x y => Fits V x ∧ Fits V y
  | _,_,.cases x k => Fits V x ∧ ∀ o, Fits V (k o)
  | _,_,.con o => V.knows _ o
  | _,_,.split x k => Fits V x ∧ ∀ o, V.knows _ o → Fits V (k o)

def Env (F : G → Type) (X : H → Type) : List (Ty H G) → Type
  | [] => Unit
  | a::g => a.on F X × Env F X g

def eval (V : Version S) : ∀ {g a}, Term S g a → Env S.F V.X g → a.on S.F V.X
  | _,_,.here,e => e.1
  | _,_,.there t,e => eval V t e.2
  | _,_,.use c,_ => V.run c
  | _,_,.lam t,e => fun x => eval V t (x,e)
  | _,_,.app f x,e => eval V f e (eval V x e)
  | _,_,.pack x y,e => (eval V x e,eval V y e)
  | _,_,.fst p,e => (eval V p e).1
  | _,_,.snd p,e => (eval V p e).2
  | _,_,.val o,_ => o
  | _,_,.cases x k,e => eval V (k (eval V x e)) e
  | _,_,.con o,_ => o
  | _,_,.split x k,e => eval V (k (eval V x e)) e

/-- 新しい版は、古い版の宣言と構成子を全部持つ(`more`、`wider`)。法則は、古い版にある宣言だけに求める。 -/
structure Exchange (V W : Version S) where
  R : ∀ i, V.X i → W.X i → Prop
  move : ∀ i, V.X i → W.X i
  more : ∀ c, V.has c → W.has c
  wider : ∀ j o, V.knows j o → W.knows j o
  closed : ∀ c, V.has c → Rel V.knows R (S.ty c) (V.run c) (W.run c)
  moved : ∀ i s, V.Valid i s → R i s (move i s)
  keeps : ∀ i s t, R i s t → V.Valid i s ∧ W.Valid i t

abbrev Step (S : Spec H G) (i : H) := Σ O : Type, Term S [.hole i] (.pair (.hole i) (.data O))
abbrev Answer := Σ O : Type, O
def Step.next (V : Version S) {i} (p : Step S i) (s : V.X i) : V.X i := (eval V p.2 (s,())).1
def Step.answer (V : Version S) {i} (p : Step S i) (s : V.X i) : Answer := ⟨p.1,(eval V p.2 (s,())).2⟩

/-- 使用中の状態。最初の版の開始から、その時の版で書ける仕事と、移行を、好きな順に行ったもの。 -/
inductive Reached {i : H} : (V : Version S) → V.X i → Prop
  | start {V} (t : Term S [] (.hole i)) (ok : Fits V t) : Reached V (eval V t ())
  | step {V s} (h : Reached V s) (p : Step S i) (ok : Fits V p.2) : Reached V (p.next V s)
  | move {V W s} (h : Reached V s) (x : Exchange V W) : Reached W (x.move i s)

def stay {i : H} (V : Version S) : V.X i → List (Step S i) → List Answer
  | _,[] => []
  | s,p::ps => p.answer V s::stay V (p.next V s) ps

/-- 版を移る時に、移行先で残りの仕事に課す条件。完了した仕事は検査しない。 -/
def FitsAll {i : H} (V : Version S) (ps : List (Step S i)) :=
  ∀ p ∈ ps, Fits V p.2

inductive Play {i : H} (allow : Version S → List (Step S i) → Prop) :
    (V : Version S) → V.X i → List (Step S i) → List Answer → Prop
  | done {V s} : Play allow V s [] []
  | step {V s p ps os} (h : Play allow V (p.next V s) ps os) :
      Play allow V s (p::ps) (p.answer V s::os)
  | move {V W s ps os} (x : Exchange V W) (ok : allow W ps)
      (h : Play allow W (x.move i s) ps os) : Play allow V s ps os

theorem Play.weaken {i : H} {P Q : Version S → List (Step S i) → Prop}
    {V s ps os} (p : Play P V s ps os) (le : ∀ W rest, P W rest → Q W rest) :
    Play Q V s ps os := by
  induction p with
  | done => exact .done
  | step _ ih => exact .step ih
  | move x ok _ ih => exact .move x (le _ _ ok) ih

end Versioned
