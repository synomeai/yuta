import Yuta.Lab_OneRule_Versioned

/-! UK-H72 の3回目の文と証明。移行先ごとに残りの仕事を検査する。 -/
namespace OneRule3

open Versioned
variable {H G : Type} {S : Spec H G}

def Related {F : G → Type} {X Y : H → Type} (old : ∀ j, F j → Prop) (R : ∀ i, X i → Y i → Prop) :
    (g : List (Ty H G)) → Env F X g → Env F Y g → Prop
  | [],_,_ => True
  | a::g,x,y => Rel old R a x.1 y.1 ∧ Related old R g x.2 y.2

/-- 比較には移行元の Fits と、その版の宣言についての関係保存だけを使う。 -/
theorem fundamental {V W : Version S} {R : ∀ i, V.X i → W.X i → Prop}
    (closed : ∀ c, V.has c → Rel V.knows R (S.ty c) (V.run c) (W.run c))
    {g a} (t : Term S g a) (ok : Fits V t) {e e'} (h : Related V.knows R g e e') :
    Rel V.knows R a (eval V t e) (eval W t e') := by
  induction t with
  | here => exact h.1
  | there _ ih => exact ih ok h.2
  | use c => exact closed c ok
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

theorem abstraction {V W : Version S} (x : Exchange V W)
    {g a} (t : Term S g a) (ok : Fits V t) {e e'} (h : Related V.knows x.R g e e') :
    Rel V.knows x.R a (eval V t e) (eval W t e') :=
  fundamental (V := V) (W := W) x.closed t ok h

theorem stepRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (p : Step S i) (ok : Fits V p.2) :
    x.R i (p.next V s) (p.next W t) ∧ p.answer V s = p.answer W t := by
  have a := abstraction x p.2 ok (e := (s,())) (e' := (t,())) ⟨r,trivial⟩
  exact ⟨a.1, congrArg (fun y => (⟨p.1,y⟩ : Answer)) a.2⟩

/-- 次の交換があるときだけ Valid を取り出す。移行をまたいで過去を再実行しない。 -/
def Ready {i : H} (V : Version S) (s : V.X i) :=
  ∀ {W}, Exchange V W → V.Valid i s

theorem Ready.step {i : H} {V : Version S} {s : V.X i} (h : Ready V s)
    (p : Step S i) (ok : Fits V p.2) : Ready V (p.next V s) :=
  fun x => (x.keeps i _ _ (stepRelated x (x.moved i _ (h x)) p ok).1).1

theorem Ready.move {i : H} {V W : Version S} {s : V.X i} (h : Ready V s)
    (x : Exchange V W) : Ready W (x.move i s) :=
  fun _ => (x.keeps i _ _ (x.moved i _ (h x))).2

theorem Reached.valid {i : H} {V : Version S} {s : V.X i} (h : Reached V s) : Ready V s := by
  induction h with
  | start t ok =>
    intro W x
    exact (x.keeps i _ _ (abstraction x t ok (e := ()) (e' := ()) trivial)).1
  | step _ p ok ih => exact ih.step p ok
  | move _ x ih => exact ih.move x

theorem stayRelated {V W : Version S} (x : Exchange V W) {i s t} (r : x.R i s t)
    (ps : List (Step S i)) (ok : FitsAll V ps) : stay V s ps = stay W t ps := by
  induction ps generalizing s t with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := stepRelated x r p (ok p (List.Mem.head _))
    change p.answer V s :: stay V (p.next V s) ps = p.answer W t :: stay W (p.next W t) ps
    exact congr (congrArg List.cons b) (ih a (fun q h => ok q (.tail _ h)))

/-- 6. 残りの仕事は、移るたびに移行先でも書けることを求める。済んだ仕事は実行時の版で書ければよい。 -/
theorem playReady {i : H} {V : Version S} {s : V.X i} (h : Ready V s) {ps os} (ok : FitsAll V ps)
    (p : Play FitsAll V s ps os) : os = stay V s ps := by
  induction p with
  | done => rfl
  | step _ ih =>
    exact congrArg (List.cons _) (ih (h.step _ (ok _ (List.Mem.head _)))
      (fun q m => ok q (.tail _ m)))
  | move x fits _ ih =>
    exact (ih (h.move x) fits).trans (stayRelated x (x.moved i _ (h x)) _ ok).symm

theorem grown {i : H} {V : Version S} {s : V.X i} (h : Reached V s) {ps os} (ok : FitsAll V ps)
    (p : Play FitsAll V s ps os) : os = stay V s ps :=
  playReady (Reached.valid h) ok p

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
  refine (Rel.congr (Q := join R (fun a b => ∃ z, p z = a ∧ q z = b)) ?_ t).mpr (law T U P p q)
  rintro (_|i) a b
  · constructor
    · exact fun h => ⟨⟨(a,b),h⟩,rfl,rfl⟩
    · rintro ⟨⟨⟨_,_⟩,h⟩,rfl,rfl⟩
      exact h
  · exact Iff.rfl

#print axioms grown
#print axioms span

end OneRule3
