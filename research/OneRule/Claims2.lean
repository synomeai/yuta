/-! UK-H72 の2回目の主張(README.md の「反例を受けて直した所」)。1回目の Claims.lean と同じ形で、
増えるインターフェースと、型引数の法則を足した。変わったのは `grow`、`has`、`knows`、`Fits`、`Reached`、`span`。 -/
namespace OneRule2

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

inductive Play {i : H} : (V : Version S) → V.X i → List (Step S i) → List Answer → Prop
  | done {V s} : Play V s [] []
  | step {V s p ps os} (h : Play V (p.next V s) ps os) : Play V s (p::ps) (p.answer V s::os)
  | move {V W s ps os} (x : Exchange V W) (h : Play W (x.move i s) ps os) : Play V s ps os

def stay {i : H} (V : Version S) : V.X i → List (Step S i) → List Answer
  | _,[] => []
  | s,p::ps => p.answer V s::stay V (p.next V s) ps

/-- 6. 使用中のどの状態からでも、その版で書ける仕事なら、この先いつ何回移しても、移らずに続けた答えと同じ。
途中の版にしかない宣言を使った後でもよい。`more` を外すと壊れる(Drop、Route)。 -/
theorem grown {i : H} {V : Version S} {s : V.X i} (h : Reached V s) {ps os} (ok : ∀ p ∈ ps, Fits V p.2)
    (p : Play V s ps os) : os = stay V s ps := sorry

/-! ### 型引数 -/

/-- 型引数は `none` に置く。 -/
def with_ (X : H → Type) (T : Type) : Option H → Type
  | some i => X i
  | none => T
def join {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) {T U : Type} (Q : T → U → Prop) :
    ∀ i, with_ X T i → with_ Y U i → Prop
  | some i => R i
  | none => Q

/-- 7. 任意の関係 `Q` は、共通の型 `P` からの2つの関数で書ける。だから `law` には関係を渡さず、
`[T, U, P](p: P -> T, q: P -> U)` を渡せば、どの `Q` についても成り立つ。型の形にも、`f` が `T` の中身を見ないことにも条件は要らない。 -/
theorem span {F : G → Type} {X Y : H → Type} (old : ∀ j, F j → Prop) (R : ∀ i, X i → Y i → Prop) (t : Ty (Option H) G)
    (f : ∀ T, t.on F (with_ X T)) (g : ∀ T, t.on F (with_ Y T))
    (law : ∀ (T U P : Type) (p : P → T) (q : P → U), Rel old (join R fun a b => ∃ z, p z = a ∧ q z = b) t (f T) (g U)) :
    ∀ (T U : Type) (Q : T → U → Prop), Rel old (join R Q) t (f T) (g U) := sorry

end OneRule2
