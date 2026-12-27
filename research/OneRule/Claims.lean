/-! UK-H72. `yuta exchange` の法則を1つの規則から作ること(README.md)の主張。先に反例を探す。
文は直してよいが、直したら理由を書く。単純な型の模型で、添字、使用量、停止は入っていない。 -/
namespace OneRule

/-- `hole i` は隠した型、`data` は両版で同じ普通の型。 -/
inductive Ty (H : Type) : Type 1 where
  | hole (i : H)
  | data (O : Type)
  | pair (a b : Ty H)
  | arrow (a b : Ty H)

variable {H : Type}

@[reducible] def Ty.on (X : H → Type) : Ty H → Type
  | .hole i => X i
  | .data O => O
  | .pair a b => a.on X × b.on X
  | .arrow a b => a.on X → b.on X

/-- **1つの規則。** 隠した型では選んだ関係、普通の型では等号、あとは型の形のとおり。 -/
def Rel {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) : (t : Ty H) → t.on X → t.on Y → Prop
  | .hole i => R i
  | .data _ => Eq
  | .pair a b => fun x y => Rel R a x.1 y.1 ∧ Rel R b x.2 y.2
  | .arrow a b => fun f g => ∀ x y, Rel R a x y → Rel R b (f x) (g y)

/-- Spec が差し出す、プログラムが使える宣言。開始の状態、操作、見る関数、本体のある関数を区別しない。 -/
structure Spec (H : Type) where
  Name : Type
  ty : Name → Ty H

/-- 1つの版。`Valid` は、その版の Spec が状態について言うこと(`∃ m, Holds(s, m)` など)で、
その版だけから決まる。ない仕様では常に真。 -/
structure Version (S : Spec H) where
  X : H → Type
  run : ∀ c, (S.ty c).on X
  Valid : ∀ i, X i → Prop

/-- 使う側のプログラム。関数を値として渡せる。 -/
inductive Term (S : Spec H) : List (Ty H) → Ty H → Type 1 where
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

def Env (X : H → Type) : List (Ty H) → Type
  | [] => Unit
  | a::g => a.on X × Env X g

variable {S : Spec H}

def eval (V : Version S) : ∀ {g a}, Term S g a → Env V.X g → a.on V.X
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

/-- `yuta exchange` が求めるもの。`closed` が1つの規則、残る2つは移行について。
両版の `Valid` を同じ形で使い、向きによる違いはない。 -/
structure Exchange (V W : Version S) where
  R : ∀ i, V.X i → W.X i → Prop
  move : ∀ i, V.X i → W.X i
  closed : ∀ c, Rel R (S.ty c) (V.run c) (W.run c)
  moved : ∀ i s, V.Valid i s → R i s (move i s)
  keeps : ∀ i s t, R i s t → V.Valid i s ∧ W.Valid i t

def Related {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) : (g : List (Ty H)) → Env X g → Env Y g → Prop
  | [],_,_ => True
  | a::g,x,y => Rel R a x.1 y.1 ∧ Related R g x.2 y.2

/-- 1. 規則を満たせば、どの使い方も関係を保つ。 -/
theorem abstraction {V W : Version S} (x : Exchange V W) {g a} (t : Term S g a) {e e'} (h : Related x.R g e e') :
    Rel x.R a (eval V t e) (eval W t e') := sorry

/-- 隠した型の値だけを並べたもの。動いているサーバーが持ってよいのはこれだけで、
隠した型を使う関数を値として持ったままの移行は扱わない。 -/
def states : List H → List (Ty H) := List.map .hole
def moveAll {V W : Version S} (m : ∀ i, V.X i → W.X i) : (l : List H) → Env V.X (states l) → Env W.X (states l)
  | [],_ => ()
  | i::l,e => (m i e.1,moveAll (V := V) (W := W) m l e.2)
def Made (V : Version S) : (l : List H) → Env V.X (states l) → Prop
  | [],_ => True
  | i::l,e => (∃ t : Term S [] (.hole i), e.1 = eval V t ()) ∧ Made V l e.2

/-- 2. 開始から作った状態を何個持っていても、一緒に移した後の答えは、古い版が続けた答えと同じ。 -/
theorem anywhere {V W : Version S} (x : Exchange V W) (l : List H) (e : Env V.X (states l)) (made : Made V l e)
    {O} (k : Term S (states l) (.data O)) : eval W k (moveAll (V := V) (W := W) x.move l e) = eval V k e := sorry

/-- 1区間の仕事: 今の状態から、次の状態と答え。 -/
abbrev Step (S : Spec H) (i : H) := Σ O : Type, Term S [.hole i] (.pair (.hole i) (.data O))
abbrev Answer := Σ O : Type, O
def Step.next (V : Version S) {i} (p : Step S i) (s : V.X i) : V.X i := (eval V p.2 (s,())).1
def Step.answer (V : Version S) {i} (p : Step S i) (s : V.X i) : Answer := ⟨p.1,(eval V p.2 (s,())).2⟩

/-- 好きな時に、好きな回数だけ版を替えながら動かしたときの答え。 -/
inductive Play {i : H} : (V : Version S) → V.X i → List (Step S i) → List Answer → Prop
  | done {V s} : Play V s [] []
  | step {V s p ps os} (h : Play V (p.next V s) ps os) : Play V s (p::ps) (p.answer V s::os)
  | move {V W s ps os} (x : Exchange V W) (h : Play W (x.move i s) ps os) : Play V s ps os

/-- 最初の版が、移らずに続けた答え。 -/
def stay {i : H} (V : Version S) : V.X i → List (Step S i) → List Answer
  | _,[] => []
  | s,p::ps => p.answer V s::stay V (p.next V s) ps

/-- 3. いつ、何回移しても、答えは最初の版が続けた答えと同じ。`Valid` が版だけで決まることを使う。
交換ごとに違う条件を選べると壊れる(2回目で応答が変わる First → Middle → Last)。 -/
theorem route {i : H} {V : Version S} (start : Term S [] (.hole i)) {ps os} (p : Play V (eval V start ()) ps os) :
    os = stay V (eval V start ()) ps := sorry

/-- 関数を含まない。 -/
def Ty.plain : Ty H → Prop
  | .hole _ | .data _ => True
  | .pair a b => a.plain ∧ b.plain
  | .arrow _ _ => False
/-- 引数に関数を取らない。 -/
def Ty.simple : Ty H → Prop
  | .hole _ | .data _ => True
  | .pair a b => a.simple ∧ b.simple
  | .arrow a b => a.plain ∧ b.simple

/-- 4. 引数に関数を取らない操作では、規則は関係の合成で保たれる。`save`/`resume` は、中間に「状態の表す値」を置いた場合。
`simple` を外すと壊れるはず(docs/kernel/uk-observation.md の `arrowGap`)。 -/
theorem compose {X Y Z : H → Type} {R : ∀ i, X i → Y i → Prop} {Q : ∀ i, Y i → Z i → Prop} (t : Ty H) (ok : t.simple)
    {x y z} (p : Rel R t x y) (q : Rel Q t y z) : Rel (fun i a c => ∃ b, R i a b ∧ Q i b c) t x z := sorry

/-- 型引数を持つ関数。型引数は `none` に置く。 -/
def with_ (X : H → Type) (T : Type) : Option H → Type
  | some i => X i
  | none => T
def join {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) {T U : Type} (Q : T → U → Prop) :
    ∀ i, with_ X T i → with_ Y U i → Prop
  | some i => R i
  | none => Q

/-- 5. 型引数では等号の法則 `f[T](…) == f@2[T](…)` だけを求めれば足りる。`f` は `T` の中身を知らずに検査されている(`same`)。
使う側が `T` に隠した型を入れて、両版で違う型になる場合も含む。`simple` が要るかも見たい。 -/
theorem generic {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) (t : Ty (Option H)) (ok : t.simple)
    (f : ∀ T, t.on (with_ X T)) (g : ∀ T, t.on (with_ Y T))
    (same : ∀ T U (Q : T → U → Prop), Rel (join (fun _ => Eq) Q) t (f T) (f U))
    (law : ∀ T, Rel (join R Eq) t (f T) (g T)) :
    ∀ T U (Q : T → U → Prop), Rel (join R Q) t (f T) (g U) := sorry

end OneRule
