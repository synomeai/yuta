import Yuta.Lab_OneRule_Claims3

/-! UK-H72 の固定仕様。増える公開型の添字は Empty、宣言はどの版でもすべて使える。 -/
namespace OneRule
variable {H : Type}

abbrev Ty (H : Type) := Versioned.Ty H Empty
abbrev fixedTypes (_ : Empty) := Empty
abbrev Rel {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) :=
  Versioned.Rel (F := fixedTypes) (fun _ _ => True) R
abbrev Related {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) :=
  OneRule3.Related (F := fixedTypes) (fun _ _ => True) R

/-- Spec が差し出す、プログラムが使える宣言。開始の状態、操作、見る関数、本体のある関数を区別しない。 -/
structure Spec (H : Type) where
  Name : Type
  ty : Name → Ty H

/-- 1つの版。`Valid` は、その版の Spec が状態について言うこと(`∃ m, Holds(s, m)` など)で、
その版だけから決まる。ない仕様では常に真。 -/
structure Version (S : Spec H) where
  X : H → Type
  run : ∀ c, (S.ty c).on fixedTypes X
  Valid : ∀ i, X i → Prop

variable {S : Spec H}
abbrev Spec.fixed (S : Spec H) : Versioned.Spec H Empty := ⟨fixedTypes,S.Name,S.ty⟩
abbrev Version.fixed (V : Version S) : Versioned.Version S.fixed :=
  ⟨V.X,fun _ => True,fun _ _ => True,V.run,V.Valid⟩
abbrev Term (S : Spec H) := Versioned.Term S.fixed
abbrev Env := Versioned.Env (H := H) fixedTypes
abbrev eval (V : Version S) {g a} (t : Term S g a) := Versioned.eval V.fixed t

theorem fits (V : Version S) {g a} (t : Term S g a) : Versioned.Fits V.fixed t := by
  induction t with
  | here | val | use => trivial
  | there _ ih | lam _ ih | fst _ ih | snd _ ih => exact ih
  | app _ _ f x | pack _ _ f x | cases _ _ f x => exact ⟨f,x⟩
  | @con _ j | @split _ j => cases j

/-- 全宣言が有効で増える型がないので、more と wider は自明。 -/
abbrev Exchange (V W : Version S) := Versioned.Exchange V.fixed W.fixed

/-- 共通の基本定理。使う側が必要とするのは closed だけ。移行も Valid も不要。 -/
theorem fundamental {V W : Version S} {R : ∀ i, V.X i → W.X i → Prop}
    (closed : ∀ c, Rel R (S.ty c) (V.run c) (W.run c))
    {g a} (t : Term S g a) {e e'} (h : Related R g e e') :
    Rel R a (eval V t e) (eval W t e') :=
  OneRule3.fundamental (V := V.fixed) (W := W.fixed) (R := R)
    (fun c _ => closed c) t (fits V t) h

/-- 1. 規則を満たせば、どの使い方も関係を保つ。 -/
theorem abstraction {V W : Version S} (x : Exchange V W) {g a} (t : Term S g a) {e e'} (h : Related x.R g e e') :
    Rel x.R a (eval V t e) (eval W t e') := OneRule3.abstraction x t (fits V t) h

/-- 隠した型の値だけを並べたもの。動いているサーバーが持ってよいのはこれだけで、
隠した型を使う関数を値として持ったままの移行は扱わない。 -/
def states : List H → List (Ty H) := List.map .hole
def moveAll {V W : Version S} (m : ∀ i, V.X i → W.X i) : (l : List H) → Env V.X (states l) → Env W.X (states l)
  | [],_ => ()
  | i::l,e => (m i e.1,moveAll (V := V) (W := W) m l e.2)

/-- 各状態は閉項から開始し、操作や移行を経ていてもよい。 -/
def ReachedAll (V : Version S) : (l : List H) → Env V.X (states l) → Prop
  | [],_ => True
  | i::l,e => Versioned.Reached (i := i) V.fixed e.1 ∧ ReachedAll V l e.2

theorem reachedRelated {V W : Version S} (x : Exchange V W) (l : List H)
    (e : Env V.X (states l)) (h : ReachedAll V l e) :
    Related x.R (states l) e (moveAll (V := V) (W := W) x.move l e) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨x.moved i _ (OneRule3.Reached.valid h.1 x), ih _ h.2⟩

/-- 2. 開始から作った状態を何個持っていても、一緒に移した後の答えは、古い版が続けた答えと同じ。 -/
theorem anywhere {V W : Version S} (x : Exchange V W) (l : List H) (e : Env V.X (states l)) (h : ReachedAll V l e)
    {O} (k : Term S (states l) (.data O)) : eval W k (moveAll (V := V) (W := W) x.move l e) = eval V k e := by
  exact Eq.symm (abstraction x k (reachedRelated x l e h))

/-- 固定仕様での交換だけを調べても、一般の Ready と同値になる。
移行先の状態・操作・Valid を保ったまま、全宣言を有効にできる。 -/
theorem ready_iff {i : H} (V : Version S) (s : V.X i) :
    OneRule3.Ready (i := i) V.fixed s ↔ ∀ {W : Version S}, Exchange V W → V.Valid i s := by
  refine ⟨fun h _ x => h x,?_⟩
  intro ok W x
  exact ok (W := ⟨W.X,W.run,W.Valid⟩) {x with more := fun _ _ => trivial, wider := fun _ _ _ => trivial}

/-- 3. いつ、何回移しても、答えは最初の版が続けた答えと同じ。`Valid` が版だけで決まることを使う。
交換ごとに違う条件を選べると壊れる(2回目で応答が変わる First → Middle → Last)。 -/
theorem route {i : H} {V : Version S} (start : Term S [] (.hole i)) {ps os}
    (p : Versioned.Play Versioned.FitsAll V.fixed (eval V start ()) ps os) :
    os = Versioned.stay V.fixed (eval V start ()) ps :=
  OneRule3.grown (.start start (fits V start)) (fun job _ => fits V job.2) p

/-- 型の階数の上限。0 は関数を含まず、1 は関数を引数に取らない。 -/
def Ty.orderLE : Nat → Ty H → Prop
  | _, .grow j => nomatch j
  | _, .hole _ | _, .data _ => True
  | n, .pair a b => Ty.orderLE n a ∧ Ty.orderLE n b
  | 0, .arrow _ _ => False
  | n+1, .arrow a b => Ty.orderLE n a ∧ Ty.orderLE (n+1) b

/-- 引数側に必要な向き。階数 0 なら中間の値を成分ごとに選べる。 -/
theorem factor {X Y Z : H → Type} {R : ∀ i, X i → Y i → Prop} {Q : ∀ i, Y i → Z i → Prop}
    (t : Ty H) (ok : Ty.orderLE 0 t) {a c}
    (h : Rel (fun i x z => ∃ y, R i x y ∧ Q i y z) t a c) :
    ∃ b, Rel R t a b ∧ Rel Q t b c := by
  induction t with
  | grow j => cases j
  | hole => exact h
  | data => exact ⟨a,rfl,h⟩
  | pair _ _ l r =>
    obtain ⟨x, ax, xc⟩ := l ok.1 h.1
    obtain ⟨y, ay, yc⟩ := r ok.2 h.2
    exact ⟨(x,y),⟨ax,ay⟩,xc,yc⟩
  | arrow => exact False.elim ok

/-- 4. 引数に関数を取らない操作では、規則は関係の合成で保たれる。`save`/`resume` は、中間に「状態の表す値」を置いた場合。
階数の制限を外すと壊れる（Gap.composeGap）。 -/
theorem compose {X Y Z : H → Type} {R : ∀ i, X i → Y i → Prop} {Q : ∀ i, Y i → Z i → Prop} (t : Ty H) (ok : Ty.orderLE 1 t)
    {x y z} (p : Rel R t x y) (q : Rel Q t y z) : Rel (fun i a c => ∃ b, R i a b ∧ Q i b c) t x z := by
  induction t with
  | grow j => cases j
  | hole => exact ⟨y,p,q⟩
  | data => exact Eq.trans p q
  | pair _ _ l r => exact ⟨l ok.1 p.1 q.1, r ok.2 p.2 q.2⟩
  | arrow a _ _ ih =>
    intro u w h
    obtain ⟨v, uv, vw⟩ := factor a ok.1 h
    exact ih ok.2 (p _ _ uv) (q _ _ vw)

open OneRule3 (with_ join)

/-- 型引数だけを替え、次に隠した型を替えると、両方を替えた関係になる。 -/
private theorem join_comp {X Y : H → Type} (R : ∀ i, X i → Y i → Prop)
    {T U : Type} (Q : T → U → Prop) (i x z) :
    join R Q i x z ↔ ∃ y, join (X := X) (Y := X) (fun _ => Eq) Q i x y ∧ join R (@Eq U) i y z := by
  cases i with
  | none =>
    refine ⟨fun h => ⟨z,h,rfl⟩,?_⟩
    rintro ⟨y,h,(e : y = z)⟩
    cases e; exact h
  | some i =>
    refine ⟨fun h => ⟨x,rfl,h⟩,?_⟩
    rintro ⟨y,(e : x = y),h⟩
    cases e; exact h

/-- 5. 型引数では等号の法則 `f[T](…) == f@2[T](…)` だけを求めれば足りる。`f` は `T` の中身を知らずに検査されている(`same`)。
使う側が `T` に隠した型を入れて、両版で違う型になる場合も含む。階数の制限が必要な例は Gap.genericGap に示す。 -/
theorem generic {X Y : H → Type} (R : ∀ i, X i → Y i → Prop) (t : Ty (Option H)) (ok : Ty.orderLE 1 t)
    (f : ∀ T, t.on fixedTypes (with_ X T)) (g : ∀ T, t.on fixedTypes (with_ Y T))
    (same : ∀ T U (Q : T → U → Prop), Rel (join (fun _ => Eq) Q) t (f T) (f U))
    (law : ∀ T, Rel (join R Eq) t (f T) (g T)) :
    ∀ T U (Q : T → U → Prop), Rel (join R Q) t (f T) (g U) := by
  intro T U Q
  exact (Versioned.Rel.congr (join_comp R Q) t).mpr (compose t ok (same T U Q) (law U))

/-- 多相な宣言を使う共通の項にも同じ議論が使える。中間点は旧版の U。
    型制限を課すのは項の結果だけで、個々の宣言ではない。 -/
theorem genericTerm {X Y : H → Type} {S : Spec (Option H)}
    (R : ∀ i, X i → Y i → Prop)
    (f : ∀ T c, (S.ty c).on fixedTypes (with_ X T)) (g : ∀ T c, (S.ty c).on fixedTypes (with_ Y T))
    (same : ∀ T U (Q : T → U → Prop) c, Rel (join (fun _ => Eq) Q) (S.ty c) (f T c) (f U c))
    (law : ∀ T c, Rel (join R Eq) (S.ty c) (f T c) (g T c))
    {a} (client : Term S [] a) (ok : Ty.orderLE 1 a) (T U : Type) (Q : T → U → Prop) :
    Rel (join R Q) a (eval ⟨with_ X T, f T, fun _ _ => True⟩ client ())
                     (eval ⟨with_ Y U, g U, fun _ _ => True⟩ client ()) := by
  let old := fun A => (⟨with_ X A, f A, fun _ _ => True⟩ : Version S)
  let new := fun A => (⟨with_ Y A, g A, fun _ _ => True⟩ : Version S)
  refine generic R a ok (fun A => eval (old A) client ()) (fun A => eval (new A) client ()) ?_ ?_ T U Q
  · exact fun B C P => fundamental (V := old B) (W := old C) (same B C P) client trivial
  · exact fun B => fundamental (V := old B) (W := new B) (law B) client trivial

namespace Gap

-- GenericBad.yuta の型。左は一点、右は二点、関係は全組。
abbrev X (_ : Unit) := Unit
abbrev Y (_ : Unit) := Bool
def R (_ : Unit) (_ : Unit) (_ : Bool) : Prop := True
def test : Ty (Option Unit) :=
  let s : Ty (Option Unit) := .hole (some ())
  let a : Ty (Option Unit) := .hole none
  .arrow (.arrow s a) (.arrow (.arrow a s) (.data Bool))

def f (T : Type) : test.on fixedTypes (with_ X T) := fun _ _ => false
def g (T : Type) : test.on fixedTypes (with_ Y T) :=
  fun k p => xor (p (k false)) (p (k true))

theorem genericGap :
    ¬ Ty.orderLE 1 test ∧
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
  exact fun h => genericGap.2.2.2.2 ((Versioned.Rel.congr
    (join_comp R (fun (_ : Unit) (_ : Bool) => True)) test).mpr h)

-- 型引数が関数の型に書かれているという事実だけでは same は出ない。
-- 型の非空性を判定するこの族は Lean の例で、yuta の実装ではない。
theorem noSame :
    ∃ v : ∀ T : Type, (show Ty (Option Unit) from .data Bool).on fixedTypes (with_ X T),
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
  let t := Versioned.Term.use (S := s.fixed) (g := []) ()
  refine ⟨s,v,t,fun h => h,?_⟩
  rintro w ⟨x⟩
  exact (x.keeps () _ _ (x.closed () trivial)).1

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
