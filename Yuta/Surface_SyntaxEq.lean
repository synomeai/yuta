import Yuta.Surface_Syntax

/-! Structural comparison of the source saved by a waiting function. The
nested syntax has no derived DecidableEq. Keep the tests transparent so the
kernel can check both the comparison and its soundness. -/
namespace Surface.SourceEq

def pos (p q : Pos) := p.file == q.file && p.line == q.line && p.col == q.col

theorem pos_eq (p q : Pos) : pos p q = true ↔ p = q := by
  cases p; cases q; simp [pos,and_assoc]

mutual
def pat : Pat → Pat → Bool
  | .wild p, .wild q => pos p q
  | .var p x, .var q y => pos p q && x == y
  | .ctor p x xs, .ctor q y ys => pos p q && x == y && pats xs ys
  | .tuple p x y, .tuple q u v => pos p q && pat x u && pat y v
  | _,_ => false
def pats : List Pat → List Pat → Bool
  | [],[] => true
  | x::xs,y::ys => pat x y && pats xs ys
  | _,_ => false
end

theorem pat_eq (x y : Pat) : pat x y = true ↔ x = y := by
  induction x using Pat.rec (motive_2 := fun xs => ∀ ys, pats xs ys = true ↔ xs = ys) generalizing y with
  | nil | cons => rename_i ys; cases ys <;> simp_all [pats]
  | _ => cases y <;> simp_all [pat,pos_eq,and_assoc]

mutual
def ref : TRef → TRef → Bool
  | .mk x xs,.mk y ys => x == y && refs xs ys
  | .pair b c x y,.pair d e u v => b == d && c == e && ref x u && ref y v
  | .fn b c x y,.fn d e u v => b == d && c == e && ref x u && ref y v
  | _,_ => false
def refs : List TRef → List TRef → Bool
  | [],[] => true
  | x::xs,y::ys => ref x y && refs xs ys
  | _,_ => false
end

theorem ref_eq (x y : TRef) : ref x y = true ↔ x = y := by
  induction x using TRef.rec (motive_2 := fun xs => ∀ ys, refs xs ys = true ↔ xs = ys) generalizing y with
  | nil | cons => rename_i ys; cases ys <;> simp_all [refs]
  | _ => cases y <;> simp_all [ref,and_assoc]

mutual
def syn : Syn → Syn → Bool
  | .known t,.known u => ref t u
  | .name p x ts,.name q y us => pos p q && x == y && syns ts us
  | .call p f xs,.call q g ys => pos p q && syn f g && syns xs ys
  | .same p x y,.same q u v => pos p q && syn x u && syn y v
  | .arrow p o ps t,.arrow q h qs u => pos p q && o == h && params ps qs && syn t u
  | .tuple p a b,.tuple q c d => pos p q && param a c && syn b d
  | .lam p ps b,.lam q qs d => pos p q && params ps qs && syn b d
  | .cases p x e bs,.cases q y h cs => pos p q && syn x y && e == h && arms bs cs
  | .bind p m r t x b,.bind q n s u y d =>
    pos p q && m == n && pat r s && opt t u && syn x y && syn b d
  | .rewrite p k x b,.rewrite q l y d => pos p q && k == l && syn x y && syn b d
  | .hole p x,.hole q y => pos p q && x == y
  | _,_ => false
def param : Param → Param → Bool
  | .mk p m x t,.mk q n y u => pos p q && m == n && x == y && opt t u
def opt : Option Syn → Option Syn → Bool
  | none,none => true
  | some x,some y => syn x y
  | _,_ => false
def syns : List Syn → List Syn → Bool
  | [],[] => true
  | x::xs,y::ys => syn x y && syns xs ys
  | _,_ => false
def params : List Param → List Param → Bool
  | [],[] => true
  | x::xs,y::ys => param x y && params xs ys
  | _,_ => false
def arm : Pat × Syn → Pat × Syn → Bool
  | (r,x),(s,y) => pat r s && syn x y
def arms : List (Pat × Syn) → List (Pat × Syn) → Bool
  | [],[] => true
  | x::xs,y::ys => arm x y && arms xs ys
  | _,_ => false
end

set_option maxHeartbeats 800000 in
theorem syn_eq (x y : Syn) : syn x y = true ↔ x = y := by
  revert y
  apply Syn.rec (motive_1 := fun a => ∀ b, syn a b = true ↔ a = b)
    (motive_2 := fun a => ∀ b, param a b = true ↔ a = b)
    (motive_3 := fun a => ∀ b, syns a b = true ↔ a = b)
    (motive_4 := fun a => ∀ b, params a b = true ↔ a = b)
    (motive_5 := fun a => ∀ b, arms a b = true ↔ a = b)
    (motive_6 := fun a => ∀ b, opt a b = true ↔ a = b)
    (motive_7 := fun a => ∀ b, arm a b = true ↔ a = b)
    (t := x) <;> intros <;> rename_i rhs <;> cases rhs <;>
    simp_all [syn, param, syns, params, arms, opt, arm, pos_eq, pat_eq, ref_eq, and_assoc]

theorem params_eq (xs ys : List Param) : params xs ys = true ↔ xs = ys := by
  simpa [syn,pos_eq] using syn_eq (.lam {} xs (.hole {} "")) (.lam {} ys (.hole {} ""))

#print axioms syn_eq
#print axioms params_eq
end Surface.SourceEq
