/-! UK-H72 の3回目の文と証明。反例のあった2回目(Counterexample2.lean)からの変更は Play.move の ok だけ。 -/
namespace OneRule3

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
  | move {V W s ps os} (x : Exchange V W)
      (ok : ∀ p ∈ ps, Fits W p.2) (h : Play W (x.move i s) ps os) : Play V s ps os

def stay {i : H} (V : Version S) : V.X i → List (Step S i) → List Answer
  | _,[] => []
  | s,p::ps => p.answer V s::stay V (p.next V s) ps

def Related {F : G → Type} {X Y : H → Type} (old : ∀ j, F j → Prop) (R : ∀ i, X i → Y i → Prop) :
    (g : List (Ty H G)) → Env F X g → Env F Y g → Prop
  | [],_,_ => True
  | a::g,x,y => Rel old R a x.1 y.1 ∧ Related old R g x.2 y.2

/-- 1回の比較には移行元での Fits だけを使う。 -/
theorem abstraction {V W : Version S} (x : Exchange V W)
    {g a} (t : Term S g a) (ok : Fits V t) {e e'} (h : Related V.knows x.R g e e') :
    Rel V.knows x.R a (eval V t e) (eval W t e') := by
  induction t with
  | here => exact h.1
  | there _ ih => exact ih ok h.2
  | use c => exact x.closed c ok
  | lam _ ih => exact fun _ _ r => ih ok ⟨r,h⟩
  | app _ _ f y => exact f ok.1 h _ _ (y ok.2 h)
  | pack _ _ u v => exact ⟨u ok.1 h, v ok.2 h⟩
  | fst _ ih => exact (ih ok h).1
  | snd _ ih => exact (ih ok h).2
  | val => exact rfl
  | cases t k ih arms =>
    simp only [eval]
    have eq : eval V t e = eval W t e' := ih ok.1 h
    rw [← eq]
    exact arms _ (ok.2 _) h
  | con => exact ⟨rfl,ok⟩
  | split t k ih arms =>
    simp only [eval]
    have r := ih ok.1 h
    rw [← r.1]
    exact arms _ (ok.2 _ r.2) h

theorem stepRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (p : Step S i) (ok : Fits V p.2) :
    x.R i (p.next V s) (p.next W t) ∧ p.answer V s = p.answer W t := by
  have a := abstraction x p.2 ok (e := (s,())) (e' := (t,())) ⟨r,trivial⟩
  exact ⟨a.1, congrArg (fun y => (⟨p.1,y⟩ : Answer)) a.2⟩

/-- 次の交換があるときだけ Valid を取り出す。移行をまたいで過去を再実行しない。 -/
theorem Reached.valid {i : H} {V : Version S} {s : V.X i} (h : Reached V s) :
    ∀ {W}, Exchange V W → V.Valid i s := by
  induction h with
  | start t ok =>
    intro W x
    exact (x.keeps i _ _ (abstraction x t ok (e := ()) (e' := ()) trivial)).1
  | step _ p ok ih =>
    intro W x
    exact (x.keeps i _ _ (stepRelated x (x.moved i _ (ih x)) p ok).1).1
  | move _ x ih =>
    intro _ _
    exact (x.keeps i _ _ (x.moved i _ (ih x))).2

theorem stayRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (ps : List (Step S i)) (ok : ∀ p ∈ ps, Fits V p.2) : stay V s ps = stay W t ps := by
  induction ps generalizing s t with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := stepRelated x r p (ok p (by simp))
    simp only [stay, b, ih a (fun q h => ok q (List.mem_cons_of_mem _ h))]

/-- 6. 残りの仕事は、移るたびに移行先でも書けることを求める。済んだ仕事は実行時の版で書ければよい。 -/
theorem grown {i : H} {V : Version S} {s : V.X i} (h : Reached V s) {ps os} (ok : ∀ p ∈ ps, Fits V p.2)
    (p : Play V s ps os) : os = stay V s ps := by
  induction p with
  | done => rfl
  | step _ ih =>
    simp only [stay]
    exact congrArg (List.cons _) (ih (.step h _ (ok _ (by simp)))
      (fun q m => ok q (List.mem_cons_of_mem _ m)))
  | move x fits _ ih =>
    exact (ih (.move h x) fits).trans (stayRelated x (x.moved i _ (h.valid x)) _ ok).symm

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
    ∀ (T U : Type) (Q : T → U → Prop), Rel old (join R Q) t (f T) (g U) := by
  intro T U Q
  let P := {z : T × U // Q z.1 z.2}
  let p : P → T := fun z => z.val.1
  let q : P → U := fun z => z.val.2
  have e : Q = (fun a b => ∃ z : P, p z = a ∧ q z = b) := by
    funext a b
    apply propext
    constructor
    · exact fun h => ⟨⟨(a,b),h⟩,rfl,rfl⟩
    · rintro ⟨⟨⟨a,b⟩,h⟩,rfl,rfl⟩
      exact h
  rw [e]
  exact law T U P p q

#print axioms grown
#print axioms span

end OneRule3
