/-! Claims2.lean の grown 直前までの定義をそのまま使用する。
    元の未証明の定理は取り込まない。check2.py で定義を照合する。 -/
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

namespace Counterexample

inductive Key where | A | B | C
open Key
inductive Op where | start | test

abbrev key : Ty Unit Unit := .grow ()
abbrev state : Ty Unit Unit := .hole ()
abbrev spec : Spec Unit Unit := ⟨fun _ => Key, Op, fun
  | .start => state
  | .test => .arrow (.arrow key key) (.data Bool)⟩

def version (known : Key → Prop) (test : (Key → Key) → Bool) : Version spec where
  X _ := Unit
  has _ := True
  knows _ := known
  run := fun
    | .start => ()
    | .test => test
  Valid _ _ := True

def first := version (· = A) (fun _ => true)
def middle := version (· ≠ C) (fun _ => true)
def last := version (fun _ => True) (fun k => match k B with
  | C => false
  | _ => true)

def one : Exchange first middle where
  R _ _ _ := True
  move _ _ := ()
  more _ _ := trivial
  wider := by
    intro _ x hx
    change x = A at hx
    change x ≠ C
    cases hx
    intro e
    cases e
  closed := by
    intro c _
    cases c with
    | start => trivial
    | test => exact fun _ _ _ => rfl
  moved _ _ _ := trivial
  keeps _ _ _ _ := ⟨trivial,trivial⟩

def two : Exchange middle last where
  R _ _ _ := True
  move _ _ := ()
  more _ _ := trivial
  wider _ _ _ := trivial
  closed := by
    intro c _
    cases c with
    | start => trivial
    | test =>
      intro k l related
      have h := related B B ⟨rfl, fun e => by cases e⟩
      have eq : k B = l B := h.1
      have ne : k B ≠ C := h.2
      change true = (match l B with | C => false | _ => true)
      rw [← eq]
      cases e : k B with
      | A | B => rfl
      | C => exact (ne e).elim
  moved _ _ _ := trivial
  keeps _ _ _ _ := ⟨trivial,trivial⟩

def start : Term spec [] state := Term.use (S := spec) Op.start
def branch : Key → Key
  | B => C
  | _ => A
def callback : Term spec [state] (.arrow key key) :=
  .lam (.split (j := ()) .here (fun x => .con (j := ()) (branch x)))
def job : Step spec () :=
  ⟨Bool, .pack .here (.app (Term.use (S := spec) Op.test) callback)⟩

theorem fitsFirst : Fits first job.2 := by
  refine ⟨trivial,trivial,trivial,?_⟩
  intro x hx
  cases (show x = A from hx)
  exact rfl

theorem failsMiddle : ¬ Fits middle job.2 := by
  intro h
  exact h.2.2.2 B (fun e => by cases e) rfl

theorem fitsLast : Fits last job.2 :=
  ⟨trivial,trivial,trivial,fun _ _ => trivial⟩

-- All hypotheses of grown and the negation of its conclusion.
theorem counterexample :
    ∃ (v : Version spec) (s : v.X ()) (ps : List (Step spec ())) (os : List Answer),
      Reached v s ∧ (∀ p ∈ ps, Fits v p.2) ∧ Play v s ps os ∧ os ≠ stay v s ps := by
  refine ⟨first,eval first start (),[job],[⟨Bool,false⟩],.start start trivial,?_,?_,?_⟩
  · intro p hp
    cases List.mem_singleton.mp hp
    exact fitsFirst
  · exact .move one (.move two (.step .done))
  · intro bad
    have eq : (⟨Bool,false⟩ : Answer) = ⟨Bool,true⟩ := (List.cons.inj bad).1
    cases eq

#print axioms counterexample
#print axioms fitsFirst
#print axioms failsMiddle
#print axioms fitsLast
end Counterexample
end OneRule2
