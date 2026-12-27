/-! UK-H72. Claims.lean の定義と定理の型を保存した独立な検査用ファイル。 -/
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

/-- 共通の基本定理。使う側が必要とするのは closed だけ。移行も Valid も不要。 -/
theorem fundamental {V W : Version S} {R : ∀ i, V.X i → W.X i → Prop}
    (closed : ∀ c, Rel R (S.ty c) (V.run c) (W.run c))
    {g a} (t : Term S g a) {e e'} (h : Related R g e e') :
    Rel R a (eval V t e) (eval W t e') := by
  induction t with
  | here => exact h.1
  | there _ ih => exact ih h.2
  | use c => exact closed c
  | lam _ ih => exact fun _ _ r => ih ⟨r,h⟩
  | app _ _ f x => exact f h _ _ (x h)
  | pack _ _ x y => exact ⟨x h, y h⟩
  | fst _ ih => exact (ih h).1
  | snd _ ih => exact (ih h).2
  | val => exact rfl
  | cases x k ih arms =>
    simp only [eval]
    have eq : eval V x e = eval W x e' := ih h
    rw [eq]
    exact arms _ h

/-- 1. 規則を満たせば、どの使い方も関係を保つ。 -/
theorem abstraction {V W : Version S} (x : Exchange V W) {g a} (t : Term S g a) {e e'} (h : Related x.R g e e') :
    Rel x.R a (eval V t e) (eval W t e') := fundamental (V := V) (W := W) x.closed t h

/-- 隠した型の値だけを並べたもの。動いているサーバーが持ってよいのはこれだけで、
隠した型を使う関数を値として持ったままの移行は扱わない。 -/
def states : List H → List (Ty H) := List.map .hole
def moveAll {V W : Version S} (m : ∀ i, V.X i → W.X i) : (l : List H) → Env V.X (states l) → Env W.X (states l)
  | [],_ => ()
  | i::l,e => (m i e.1,moveAll (V := V) (W := W) m l e.2)
def Made (V : Version S) : (l : List H) → Env V.X (states l) → Prop
  | [],_ => True
  | i::l,e => (∃ t : Term S [] (.hole i), e.1 = eval V t ()) ∧ Made V l e.2

theorem madeRelated {V W : Version S} (x : Exchange V W) (l : List H)
    (e : Env V.X (states l)) (made : Made V l e) :
    Related x.R (states l) e (moveAll (V := V) (W := W) x.move l e) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨⟨t, eq⟩, tail⟩ := made
    have r := abstraction x t (e := ()) (e' := ()) trivial
    have ok := (x.keeps i _ _ r).1
    exact ⟨x.moved i _ (eq.symm ▸ ok), ih _ tail⟩

/-- 2. 開始から作った状態を何個持っていても、一緒に移した後の答えは、古い版が続けた答えと同じ。 -/
theorem anywhere {V W : Version S} (x : Exchange V W) (l : List H) (e : Env V.X (states l)) (made : Made V l e)
    {O} (k : Term S (states l) (.data O)) : eval W k (moveAll (V := V) (W := W) x.move l e) = eval V k e := by
  exact Eq.symm (abstraction x k (madeRelated x l e made))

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

/-- この先の交換があるときだけ Valid を取り出す。交換のない版に
    無条件の初期不変条件や全操作の保存則を仮定しない。 -/
def Ready {i : H} (V : Version S) (s : V.X i) :=
  ∀ {W : Version S}, Exchange V W → V.Valid i s

theorem stepRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (p : Step S i) :
    x.R i (p.next V s) (p.next W t) ∧ p.answer V s = p.answer W t := by
  have h := abstraction x p.2 (e := (s,())) (e' := (t,())) ⟨r,trivial⟩
  exact ⟨h.1, congrArg (fun a => Sigma.mk (β := fun A : Type => A) p.1 a) h.2⟩

theorem stayRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (ps : List (Step S i)) : stay V s ps = stay W t ps := by
  induction ps generalizing s t with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨next, ans⟩ := stepRelated x r p
    simp only [stay, ans, ih next]

theorem playReady {i : H} {V : Version S} {s : V.X i} {ps os}
    (p : Play V s ps os) (ok : Ready V s) : os = stay V s ps := by
  induction p with
  | done => rfl
  | @step v a job ps os _ ih =>
    refine congrArg (List.cons _) (ih ?_)
    intro w x
    exact (x.keeps _ _ _ (stepRelated x (x.moved i a (ok x)) job).1).1
  | move x _ ih =>
    have r := x.moved i _ (ok x)
    exact (ih (fun _ => (x.keeps _ _ _ r).2)).trans (stayRelated x r _).symm

/-- 3. いつ、何回移しても、答えは最初の版が続けた答えと同じ。`Valid` が版だけで決まることを使う。
交換ごとに違う条件を選べると壊れる(2回目で応答が変わる First → Middle → Last)。 -/
theorem route {i : H} {V : Version S} (start : Term S [] (.hole i)) {ps os} (p : Play V (eval V start ()) ps os) :
    os = stay V (eval V start ()) ps := by
  apply playReady p
  intro w x
  exact (x.keeps _ _ _ (abstraction x start (e := ()) (e' := ()) trivial)).1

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

/-- 引数側に必要な向き。plain なら中間の値を成分ごとに選べる。 -/
theorem factor {X Y Z : H → Type} {R : ∀ i, X i → Y i → Prop} {Q : ∀ i, Y i → Z i → Prop}
    (t : Ty H) (ok : t.plain) {a c}
    (h : Rel (fun i x z => ∃ y, R i x y ∧ Q i y z) t a c) :
    ∃ b, Rel R t a b ∧ Rel Q t b c := by
  induction t with
  | hole => exact h
  | data => exact ⟨a,rfl,h⟩
  | pair _ _ l r =>
    obtain ⟨x, ax, xc⟩ := l ok.1 h.1
    obtain ⟨y, ay, yc⟩ := r ok.2 h.2
    exact ⟨(x,y),⟨ax,ay⟩,xc,yc⟩
  | arrow => exact False.elim ok

/-- 4. 引数に関数を取らない操作では、規則は関係の合成で保たれる。`save`/`resume` は、中間に「状態の表す値」を置いた場合。
`simple` を外すと壊れるはず(docs/kernel/uk-observation.md の `arrowGap`)。 -/
theorem compose {X Y Z : H → Type} {R : ∀ i, X i → Y i → Prop} {Q : ∀ i, Y i → Z i → Prop} (t : Ty H) (ok : t.simple)
    {x y z} (p : Rel R t x y) (q : Rel Q t y z) : Rel (fun i a c => ∃ b, R i a b ∧ Q i b c) t x z := by
  induction t with
  | hole => exact ⟨y,p,q⟩
  | data => exact Eq.trans p q
  | pair _ _ l r => exact ⟨l ok.1 p.1 q.1, r ok.2 p.2 q.2⟩
  | arrow a _ _ ih =>
    intro u w h
    obtain ⟨v, uv, vw⟩ := factor a ok.1 h
    exact ih ok.2 (p _ _ uv) (q _ _ vw)

/-- 型引数を持つ関数。型引数は `none` に置く。 -/
def with_ (X : H → Type) (T : Type) : Option H → Type
  | some i => X i
  | none => T
def join {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) {T U : Type} (Q : T → U → Prop) :
    ∀ i, with_ X T i → with_ Y U i → Prop
  | some i => R i
  | none => Q

/-- 多相な宣言を使う共通の項にも同じ議論が使える。中間点は旧版の U。
    型制限を課すのは項の結果だけで、個々の宣言ではない。 -/
theorem genericTerm {X Y : H → Type} {S : Spec (Option H)}
    (R : ∀ i, X i → Y i → Prop)
    (f : ∀ T c, (S.ty c).on (with_ X T)) (g : ∀ T c, (S.ty c).on (with_ Y T))
    (same : ∀ T U (Q : T → U → Prop) c, Rel (join (fun _ => Eq) Q) (S.ty c) (f T c) (f U c))
    (law : ∀ T c, Rel (join R Eq) (S.ty c) (f T c) (g T c))
    {a} (client : Term S [] a) (ok : a.simple) (T U : Type) (Q : T → U → Prop) :
    Rel (join R Q) a (eval ⟨with_ X T, f T, fun _ _ => True⟩ client ())
                     (eval ⟨with_ Y U, g U, fun _ _ => True⟩ client ()) := by
  let old := fun A => (⟨with_ X A, f A, fun _ _ => True⟩ : Version S)
  let new : Version S := ⟨with_ Y U, g U, fun _ _ => True⟩
  let L := join (X := X) (Y := X) (fun _ => Eq) Q
  let M := join R (@Eq U)
  have l := fundamental (V := old T) (W := old U) (R := L) (same T U Q)
    client (e := ()) (e' := ()) trivial
  have r := fundamental (V := old U) (W := new) (R := M) (law U)
    client (e := ()) (e' := ()) trivial
  have unit : join R Q = fun i x z => ∃ y, L i x y ∧ M i y z := by
    funext i x z
    apply propext
    cases i with
    | none =>
      constructor
      · exact fun h => ⟨z,h,rfl⟩
      · rintro ⟨y,h,(e : y = z)⟩
        cases e
        exact h
    | some i =>
      constructor
      · exact fun h => ⟨x,rfl,h⟩
      · rintro ⟨y,(e : x = y),h⟩
        cases e
        exact h
  rw [unit]
  exact compose a ok l r

/-- 5. 型引数では等号の法則 `f[T](…) == f@2[T](…)` だけを求めれば足りる。`f` は `T` の中身を知らずに検査されている(`same`)。
使う側が `T` に隠した型を入れて、両版で違う型になる場合も含む。`simple` が要るかも見たい。 -/
theorem generic {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) (t : Ty (Option H)) (ok : t.simple)
    (f : ∀ T, t.on (with_ X T)) (g : ∀ T, t.on (with_ Y T))
    (same : ∀ T U (Q : T → U → Prop), Rel (join (fun _ => Eq) Q) t (f T) (f U))
    (law : ∀ T, Rel (join R Eq) t (f T) (g T)) :
    ∀ T U (Q : T → U → Prop), Rel (join R Q) t (f T) (g U) := by
  let one : Spec (Option H) := ⟨Unit, fun _ => t⟩
  exact genericTerm (S := one) R (fun T _ => f T) (fun T _ => g T)
    (fun T U Q _ => same T U Q) (fun T _ => law T)
    (Term.use (S := one) ()) ok

namespace Gap

-- GenericBad.yuta の型。左は一点、右は二点、関係は全組。
abbrev X (_ : Unit) := Unit
abbrev Y (_ : Unit) := Bool
def R (_ : Unit) (_ : Unit) (_ : Bool) : Prop := True
def test : Ty (Option Unit) :=
  let s := Ty.hole (some ())
  let a := Ty.hole (H := Option Unit) none
  .arrow (.arrow s a) (.arrow (.arrow a s) (.data Bool))

def f (T : Type) : test.on (with_ X T) := fun _ _ => false
def g (T : Type) : test.on (with_ Y T) :=
  fun k p => xor (p (k false)) (p (k true))

theorem genericGap :
    ¬ test.simple ∧
    (∀ T U (Q : T → U → Prop), Rel (join (X := X) (Y := X) (fun _ => Eq) Q) test (f T) (f U)) ∧
    (∀ T U (Q : T → U → Prop), Rel (join (X := Y) (Y := Y) (fun _ => Eq) Q) test (g T) (g U)) ∧
    (∀ T, Rel (join R Eq) test (f T) (g T)) ∧
    ¬ Rel (join R (fun (_ : Unit) (_ : Bool) => True)) test (f Unit) (g Bool) := by
  refine ⟨fun h => h.1, ?_, ?_, ?_, ?_⟩
  · intro T U Q k l a p q b
    rfl
  · intro T U Q k l a p q b
    exact congr (congrArg xor (b _ _ (a false false rfl))) (b _ _ (a true true rfl))
  · intro T k l a p q b
    have e : l false = l true := Eq.trans (Eq.symm (a () false trivial)) (a () true trivial)
    change false = xor (q (l false)) (q (l true))
    rw [e]
    cases q (l true) <;> rfl
  · intro h
    have bad : false = true := h id id (fun _ _ _ => trivial) id id (fun _ _ _ => trivial)
    cases bad

-- この同じ実例が compose の反例。中間は旧版で T := Bool としたもの。
theorem composeGap :
    let L := join (X := X) (Y := X) (fun _ => Eq) (fun (_ : Unit) (_ : Bool) => True)
    let M := join R (@Eq Bool)
    Rel L test (f Unit) (f Bool) ∧ Rel M test (f Bool) (g Bool) ∧
    ¬ Rel (fun i x z => ∃ y, L i x y ∧ M i y z) test (f Unit) (g Bool) := by
  intro L M
  refine ⟨genericGap.2.1 _ _ _, genericGap.2.2.2.1 _, ?_⟩
  intro h
  have bad : false = true := h id id (fun _ y _ => ⟨y,trivial,rfl⟩)
    id id (fun x _ _ => ⟨x,rfl,trivial⟩)
  cases bad

-- 型引数が関数の型に書かれているという事実だけでは same は出ない。
-- 型の非空性を判定するこの族は Lean の例で、yuta の実装ではない。
theorem noSame :
    ∃ v : ∀ T : Type, (Ty.data (H := Option Unit) Bool).on (with_ X T),
      (∀ T, Rel (join (X := X) (Y := X) (fun _ => Eq) Eq) (.data Bool) (v T) (v T)) ∧
      ¬ Rel (join (X := X) (Y := X) (fun _ => Eq) (fun (_ : Empty) (_ : Unit) => True))
        (.data Bool) (v Empty) (v Unit) := by
  classical
  refine ⟨fun T => if Nonempty T then true else false, fun _ => rfl, ?_⟩
  change ¬ (if Nonempty Empty then true else false) = (if Nonempty Unit then true else false)
  have no : ¬ Nonempty Empty := fun ⟨e⟩ => nomatch e
  rw [ite_eq_right no, ite_eq_left (show Nonempty Unit from ⟨()⟩)]
  intro bad
  cases bad

-- Valid の定義だけから開始条件は出ない。この版には出ていく交換がない。
theorem invalidStart :
    ∃ (s : Spec Unit) (v : Version s) (t : Term s [] (.hole ())),
      ¬ v.Valid () (eval v t ()) ∧ ∀ w, ¬ Nonempty (Exchange v w) := by
  let s : Spec Unit := ⟨Unit, fun _ => .hole ()⟩
  let v : Version s := ⟨X, fun _ => (), fun _ _ => False⟩
  let t := Term.use (S := s) (g := []) ()
  refine ⟨s,v,t,fun h => h,?_⟩
  rintro w ⟨x⟩
  exact (x.keeps () _ _ (x.closed ())).1

end Gap
#print axioms Gap.noSame
#print axioms Gap.invalidStart
#print axioms Gap.genericGap
#print axioms Gap.composeGap

#print axioms abstraction
#print axioms anywhere
#print axioms route
#print axioms compose
#print axioms generic
end OneRule
