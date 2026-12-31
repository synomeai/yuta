import research.CoGeneration.Family

/-! A single signature generates contexts and terms. Γ records the
length of every bound vector. An extension stores an actual vector in
its environment. Each new element costs one token, reading is pure. -/
namespace CoGeneration.Kernel
abbrev Ctx := List Nat
inductive Expr where
  | empty
  | var (i : Nat)
  | push (b : Bool) (x : Expr)
  | cat (x y : Expr)
  | bind (x y : Expr)
deriving Repr, DecidableEq

inductive Ix where
  | ctx (g : Ctx)
  | vec (g : Ctx) (e : Expr) (len : Nat)

open Ix
inductive Rule : Ix → Type where
  | nil : Rule (.ctx [])
  | ext (g : Ctx) (n : Nat) : Rule (.ctx (n::g))
  | empty (g : Ctx) : Rule (.vec g .empty 0)
  | var (g : Ctx) (i n : Nat) (ok : g[i]? = some n) : Rule (.vec g (.var i) n)
  | push (g : Ctx) (b : Bool) (x : Expr) (n : Nat) : Rule (.vec g (.push b x) (n+1))
  | cat (g : Ctx) (x y : Expr) (n m : Nat) : Rule (.vec g (.cat x y) (n+m))
  | bind (g : Ctx) (x y : Expr) (n m : Nat) : Rule (.vec g (.bind x y) m)

structure Args where
  pos : Type
  ix : pos → Ix
def one (i : Ix) : Args := ⟨Unit,fun _ => i⟩
def two (i j : Ix) : Args := ⟨Bool,fun p => if p then j else i⟩
def args : ∀ {i}, Rule i → Args
  | _, .nil => ⟨Empty,Empty.elim⟩
  | _, .ext g _ => one (.ctx g)
  | _, .empty g => one (.ctx g)
  | _, .var g .. => one (.ctx g)
  | _, .push g _ x n => one (.vec g x n)
  | _, .cat g x y n m => two (.vec g x n) (.vec g y m)
  | _, .bind g x y n m => two (.vec g x n) (.vec (n::g) y m)

def S : Sig Ix := ⟨Rule,fun _ a => (args a).pos,fun _ a => (args a).ix⟩
abbrev Cost (_ : Ix) := Nat
def charge : Alg S Cost
  | _, .nil, _ => 0
  | _, .ext .., u | _, .empty .., u | _, .var .., u => u ()
  | _, .push .., u => u () + 1
  | _, .cat .., u | _, .bind .., u => u false + u true

abbrev Proof (i : Ix) (r : Nat) := Joint (computed charge) i r
def Valid (i : Ix) (r : Nat) := Nonempty (Proof i r)

/-- An executable pass, defined without mentioning derivations. -/
def infer (g : Ctx) : Expr → Option (Nat × Nat)
  | .empty => some (0,0)
  | .var i => g[i]?.map fun n => (n,0)
  | .push _ x => (infer g x).map fun (n,r) => (n+1,r+1)
  | .cat x y => do
    let (n,r) ← infer g x
    let (m,s) ← infer g y
    return (n+m,r+s)
  | .bind x y => do
    let (n,r) ← infer g x
    let (m,s) ← infer (n::g) y
    return (m,r+s)

def Reports : Ix → Nat → Prop
  | .ctx _, r => r = 0
  | .vec g e n, r => infer g e = some (n,r)

theorem sound (i) (t : Tree S i) : Reports i (fold charge i t) := by
  induction t with
  | node a k ih =>
    change Rule _ at a
    cases a with
    | nil => rfl
    | ext => exact ih ()
    | empty =>
      have h : fold charge _ (k ()) = 0 := ih ()
      simp [Reports,fold,charge,infer,h]
    | var g i n e =>
      have h : fold charge _ (k ()) = 0 := ih ()
      simp [Reports,fold,charge,infer,e,h]
    | push g b x n =>
      have h : infer g x = some (n,fold charge _ (k ())) := ih ()
      simp [Reports,fold,charge,infer,h]
    | cat g x y n m =>
      have u : infer g x = some (n,fold charge _ (k false)) := ih false
      have v : infer g y = some (m,fold charge _ (k true)) := ih true
      simp [Reports,fold,charge,infer,u,v]
    | bind g x y n m =>
      have u : infer g x = some (n,fold charge _ (k false)) := ih false
      have v : infer (n::g) y = some (m,fold charge _ (k true)) := ih true
      simp [Reports,fold,charge,infer,u,v]

def context : ∀ g, Tree S (.ctx g)
  | [] => .node .nil (fun x => nomatch x)
  | n::g => .node (.ext g n) (fun _ => context g)

theorem build (g : Ctx) (e : Expr) (n r : Nat) (ok : infer g e = some (n,r)) :
    Nonempty (Tree S (.vec g e n)) := by
  induction e generalizing g n r with
  | empty =>
    cases ok
    exact ⟨.node (.empty g) (fun _ => context g)⟩
  | var i =>
    obtain ⟨u,p,a⟩ := Option.map_eq_some_iff.mp ok
    cases a
    exact ⟨.node (.var g i n p) (fun _ => context g)⟩
  | push b x ih =>
    obtain ⟨⟨u,v⟩,p,a⟩ := Option.map_eq_some_iff.mp ok
    cases a
    obtain ⟨t⟩ := ih g u v p
    exact ⟨.node (.push g b x u) (fun _ => t)⟩
  | cat x y i j =>
    obtain ⟨⟨u,v⟩,p,a⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨w,z⟩,q,b⟩ := Option.bind_eq_some_iff.mp a
    cases b
    obtain ⟨t⟩ := i g u v p
    obtain ⟨s⟩ := j g w z q
    exact ⟨.node (.cat g x y u w) (fun | false => t | true => s)⟩
  | bind x y i j =>
    obtain ⟨⟨u,v⟩,p,a⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨w,z⟩,q,b⟩ := Option.bind_eq_some_iff.mp a
    cases b
    obtain ⟨t⟩ := i g u v p
    obtain ⟨s⟩ := j (u::g) n z q
    exact ⟨.node (.bind g x y u n) (fun | false => t | true => s)⟩

theorem checking (g : Ctx) (e : Expr) (n r : Nat) :
    Valid (.vec g e n) r ↔ infer g e = some (n,r) := by
  constructor
  · rintro ⟨p⟩
    have a := (computedIff charge _ _ _).mp ⟨recover _ _ p⟩
    dsimp only at a
    rw [a]
    exact sound _ (erase _ _ p)
  · intro h
    obtain ⟨t⟩ := build g e n r h
    have eq : infer g e = some (n,fold charge _ t) := sound _ t
    have a := congrArg Prod.snd (Option.some.inj (h.symm.trans eq))
    change r = fold charge _ t at a
    subst r
    exact ⟨attach _ _ t _ (certify charge _ t)⟩

theorem unique (g : Ctx) (e : Expr) (n m r s : Nat)
    (a : Valid (.vec g e n) r) (b : Valid (.vec g e m) s) : n = m ∧ r = s :=
  Prod.mk.inj (Option.some.inj (((checking ..).mp a).symm.trans ((checking ..).mp b)))

end CoGeneration.Kernel
