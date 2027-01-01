import research.Locality.Resolution

namespace GeneratedBoundary
open CoGeneration.Simultaneous

abbrev Mask := Nat → Prop
def Agree (A : Mask) (d e : Store) := ∀ i, A i → d[i]? = e[i]?

/-- De Bruijn index zero disappears at a binder. The producer is strict. -/
def reads : Raw → Nat → Bool
  | .top, i => i == 0
  | .lit _, _ => false
  | .wk _, 0 => false
  | .wk x, i+1 => reads x i
  | .add x y, i | .seq x y, i => reads x i || reads y i
  | .len x, i | .fill x, i | .request _ x, i => reads x i
  | .bind x y, i => reads x i || reads y (i+1)

theorem stable (x : Raw) {d e : Store} (h : Agree (fun i => reads x i) d e) : run x d = run x e := by
  induction x generalizing d e with
  | top =>
    have b := h 0 rfl
    simpa [run,List.head?_eq_getElem?] using congrArg (Option.map (fun v => (v, ([] : Trace)))) b
  | lit => rfl
  | wk x ih =>
    simp only [run]
    exact ih (fun i a => by simpa using h (i+1) a)
  | len x ih | fill x ih | request _ x ih => simp only [run,ih (d := d) (e := e) h]
  | add x y l r | seq x y l r =>
    have a := l (d := d) (e := e) (fun i t => h i (by simp [reads,t]))
    have b := r (d := d) (e := e) (fun i t => h i (by simp [reads,t]))
    simp only [run,a,b]
  | bind x y l r =>
    have a := l (d := d) (e := e) (fun i t => h i (by simp [reads,t]))
    have b (v : Value) : run y (v::d) = run y (v::e) := by
      apply r
      rintro (_|i) t
      · rfl
      · exact h i (by simp [reads,show reads y (i+1) = true from t])
    simp only [run,a,b]

variable {g : World} {a : Fam g}
def deps : Ty g a → Nat → Bool
  | .num _ => fun _ => false
  | .vec (x := x) _ => reads x

theorem typeStable (t : Ty g a) {d e : g.Env}
    (u : Agree (fun i => deps t i) (g.read d) (g.read e)) : a d = a e := by
  cases t with
  | num => rfl
  | @vec _ x v r n =>
    have eq := stable x u
    rw [n.sound,n.sound] at eq
    simp [pack] at eq
    exact congrArg Code.vec (Value.num.inj eq.1)

inductive Layout : World → Type 1 where
  | empty : Layout nil
  | snoc {g : World} {a : Fam g} (l : Layout g) (t : Ty g a) : Layout (ext g a)

mutual
  def layout {g} : Con g → Layout g
    | .empty => .empty
    | .snoc t => .snoc (ofTy t) t
  def ofTy {g a} : Ty g a → Layout g
    | .num c => layout c
    | .vec n => ofTm n
  def ofTm {g x a v r} : Tm g x a v r → Layout g
    | .top t => .snoc (ofTy t) t
    | .wk t _ => .snoc (ofTy t) t
    | .lit c _ => layout c
    | .add t _ => ofTm t
    | .fill t => ofTm t
    | .len t => ofTm t
    | .bind t _ => ofTm t
    | .spend _ t => ofTm t
end
end GeneratedBoundary
