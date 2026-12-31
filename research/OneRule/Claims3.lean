import research.OneRule.Versioned

/-! UK-H72 の3回目の文と証明。反例のあった2回目(Counterexample2.lean)からの変更は Play.move の ok だけ。 -/
namespace OneRule3

open Versioned
variable {H G : Type} {S : Spec H G}

inductive Play {i : H} : (V : Version S) → V.X i → List (Step S i) → List Answer → Prop
  | done {V s} : Play V s [] []
  | step {V s p ps os} (h : Play V (p.next V s) ps os) : Play V s (p::ps) (p.answer V s::os)
  | move {V W s ps os} (x : Exchange V W)
      (ok : ∀ p ∈ ps, Fits W p.2) (h : Play W (x.move i s) ps os) : Play V s ps os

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
    exact (ih (.move h x) fits).trans (stayRelated x (x.moved i _ (Reached.valid h x)) _ ok).symm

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
