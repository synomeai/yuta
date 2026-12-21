import K95.Capture

namespace Yuta.K95.Sim
open K92

-- Successful evaluation from some fuel onward. No equal-depth assumption.
def Returns (g : List Val) (b : IR) (v : Val) :=
  ∃ n, ∀ k, n ≤ k → run k g b = .ok v

inductive Ty where
  | bit
  | fn (a b : Ty)
  | pair (a b : Ty)

-- Compare functions by applying them to related arguments. Saved frames
-- can have different lengths and different representations.
def Related : Ty → Val → Val → Prop
  | .bit,x,y => ∃ b : Bool, x = .tag b.toNat [] ∧ y = .tag b.toNat []
  | .pair a b,x,y => ∃ i j k l, x = .tag 0 [i,j] ∧ y = .tag 0 [k,l] ∧
      Related a i k ∧ Related b j l
  | .fn a b,x,y => ∃ p q g h, x = .closure p g ∧ y = .closure q h ∧
      ∀ i j, Related a i j → ∃ v w,
        Returns (i::g) p v ∧ Returns (j::h) q w ∧ Related b v w

def Same (g h : List Val) (p q : IR) (a : Ty) :=
  ∃ x y, Returns g p x ∧ Returns h q y ∧ Related a x y

variable {g h : List Val} {x y v w : Val} {p q f r : IR} {a b : Ty}

theorem nonempty (e : Related a x y) : x ≠ .empty ∧ y ≠ .empty := by
  cases a <;> simp only [Related] at e <;> grind

theorem variableRead {i : Nat} (l : g[i]? = some x) (ok : x ≠ .empty) :
    Returns g (.v i) x := by
  refine ⟨1,?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    rw [run]
    simp only [K92.get,l]
    cases x <;> first | contradiction | rfl

theorem call (hf : Returns g f (.closure p h)) (hx : Returns g q x)
    (hb : Returns (x::h) p v) : Returns g (.app f q) v := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hx
  obtain ⟨l,hl⟩ := hb
  refine ⟨max i (max j l)+1,?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    rw [run,hi n (by omega),hj n (by omega)]
    exact hl n (by omega)

theorem app (fn : Same g h f r (.fn a b)) (arg : Same g h p q a) :
    Same g h (.app f p) (.app r q) b := by
  obtain ⟨_,_,l,t,e⟩ := fn
  rw [Related] at e
  obtain ⟨_,_,_,_,rfl,rfl,use⟩ := e
  obtain ⟨_,_,i,j,u⟩ := arg
  obtain ⟨_,_,m,n,s⟩ := use _ _ u
  exact ⟨_,_,call l i m,call t j n,s⟩

theorem packed (px : Returns g p x) (qy : Returns g q y) :
    Returns g (.tag 0 [p,q]) (.tag 0 [x,y]) := by
  obtain ⟨i,hi⟩ := px
  obtain ⟨j,hj⟩ := qy
  refine ⟨max i j + 1,?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    rw [run]
    simp only [List.mapM_cons,hi n (by omega),hj n (by omega)]
    rfl

theorem pair (l : Same g h p q a) (r' : Same g h f r b) :
    Same g h (.tag 0 [p,f]) (.tag 0 [q,r]) (.pair a b) := by
  obtain ⟨_,_,i,j,u⟩ := l
  obtain ⟨_,_,k,l',s⟩ := r'
  exact ⟨_,_,packed i k,packed j l',by rw [Related]; exact ⟨_,_,_,_,rfl,rfl,u,s⟩⟩

def branch (c l r : IR) := IR.cases false c [(0,l),(0,r)]
theorem choose {z : Bool} (hc : Returns g f (.tag z.toNat []))
    (hb : Returns g (if z then q else p) v) : Returns g (branch f p q) v := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := hb
  refine ⟨max i j + 2,?_⟩
  intro k hk
  match k with
  | 0 | 1 => omega
  | n+2 =>
    rw [branch,run,hi (n+1) (by omega)]
    cases z <;> exact hj n (by omega)

theorem branching {l l' : IR} (c : Same g h f r .bit)
    (lo : Same g h p q a) (hi : Same g h l l' a) :
    Same g h (branch f p l) (branch r q l') a := by
  obtain ⟨_,_,i,j,z⟩ := c
  rw [Related] at z
  obtain ⟨z,rfl,rfl⟩ := z
  have a' : Same g h (if z then l else p) (if z then l' else q) a := by
    cases z
    · exact lo
    · exact hi
  obtain ⟨_,_,k,m,s⟩ := a'
  exact ⟨_,_,choose i k,choose j m,s⟩

end Yuta.K95.Sim

namespace Yuta.K95.Sim
open K92

-- An open environment on the left and the specialized one on the right.
-- A read is justified by a related value supplied by the right code.
abbrev ContextRel := List Val → List Val → Prop
def Supplies (R : ContextRel) (i : Nat) (q : IR) (a : Ty) :=
  ∀ g h, R g h → ∃ x y, g[i]? = some x ∧ Returns h q y ∧ Related a x y

def enter (R : ContextRel) (mask : List Bool) (a : Ty) : ContextRel :=
  fun g h => ∃ s t x y, R s t ∧ Related a x y ∧
    g = x::retain mask s ∧ h = y::t

-- Proof-relevant tests of which free positions are needed happen under
-- enter. A closure that reads a dropped port cannot use its old proof.
inductive Link : ContextRel → IR → IR → Ty → Prop where
  | bit (z : Bool) : Link R (.tag z.toNat []) (.tag z.toNat []) .bit
  | read : Supplies R i q a → Link R (.v i) q a
  | lam : Link (enter R m a) p q b → Link R (.capture m p) (.lam q) (.fn a b)
  | app : Link R f r (.fn a b) → Link R p q a → Link R (.app f p) (.app r q) b
  | pair : Link R p q a → Link R f r b → Link R (.tag 0 [p,f]) (.tag 0 [q,r]) (.pair a b)
  | cond : Link R f r .bit → Link R p q a → Link R l u a →
      Link R (branch f p l) (branch r q u) a

variable {R : ContextRel} {g h : List Val} {p q : IR} {a b : Ty}

theorem head (m : List Bool) : Supplies (enter R m a) 0 (.v 0) a := by
  rintro _ _ ⟨_,_,x,y,_,r,rfl,rfl⟩
  exact ⟨x,y,rfl,variableRead rfl (nonempty r).2,r⟩

theorem retainPort {i m} (hit : m[i]? = some true)
    (e : ∀ g h, R g h → ∃ x, g[i]? = some x ∧ ∀ y, ∃ z, Returns (y::h) q z ∧ Related b x z) :
    Supplies (enter R m a) (i+1) q b := by
  rintro _ _ ⟨s,t,x,y,st,_,rfl,rfl⟩
  obtain ⟨v,hv,ok⟩ := e s t st
  obtain ⟨z,hz,r⟩ := ok y
  exact ⟨v,z,by simpa [Capture.kept hit] using hv,hz,r⟩

theorem simulation (d : Link R p q a) (ctx : R g h) : Same g h p q a := by
  induction d generalizing g h with
  | bit z =>
    have v (s : List Val) : Returns s (.tag z.toNat []) (.tag z.toNat []) := by
      refine ⟨1,?_⟩
      intro n hn; cases n with
      | zero => omega
      | succ => rfl
    exact ⟨_,_,v g,v h,by rw [Related]; exact ⟨z,rfl,rfl⟩⟩
  | read pr =>
    obtain ⟨x,y,hx,hy,r⟩ := pr _ _ ctx
    exact ⟨_,_,variableRead hx (nonempty r).1,hy,r⟩
  | @lam R m a p q b _ ih =>
    refine ⟨.closure p (retain m g),.closure q h,⟨1,?_⟩,⟨1,?_⟩,?_⟩
    · intro n hn; cases n with
      | zero => omega
      | succ => rfl
    · intro n hn; cases n with
      | zero => omega
      | succ => rfl
    · rw [Related]
      exact ⟨_,_,_,_,rfl,rfl,fun x y z => ih ⟨g,h,x,y,ctx,z,rfl,rfl⟩⟩
  | app _ _ i j => exact app (i ctx) (j ctx)
  | pair _ _ i j => exact pair (i ctx) (j ctx)
  | cond _ _ _ i j k => exact branching (i ctx) (j ctx) (k ctx)

theorem observed (d : Link R p q .bit) (ctx : R g h) :
    ∃ n, ∀ k, n ≤ k → run k g p = run k h q := by
  obtain ⟨_,_,⟨i,hi⟩,⟨j,hj⟩,r⟩ := simulation d ctx
  rw [Related] at r
  obtain ⟨_,rfl,rfl⟩ := r
  exact ⟨max i j,fun k hk => (hi k (by omega)).trans (hj k (by omega)).symm⟩

end Yuta.K95.Sim

namespace Yuta.K95.Sim
open K92

-- A value in an outer local binder is retained through one more closure.
theorem outer {R : ContextRel} {m a b} :
    Supplies (enter (enter R m a) [true,false] b) 1 (.v 1) a := by
  rintro _ _ ⟨_,_,_,_,⟨_,_,x,y,_,r,rfl,rfl⟩,_,rfl,rfl⟩
  exact ⟨x,y,rfl,variableRead rfl (nonempty r).2,r⟩

def twiceBody : IR := .app (.v 1) (.app (.v 1) (.v 0))
def twiceOpen : IR := .capture [false] (.capture [true,false] twiceBody)
def twiceClosed : IR := .lam (.lam twiceBody)
def twiceTy := Ty.fn (.fn .bit .bit) (.fn .bit .bit)

theorem twice (R : ContextRel) : Link R twiceOpen twiceClosed twiceTy :=
  .lam (.lam (.app (.read outer) (.app (.read outer) (.read (head _)))))

-- A provider can have an arbitrarily complex closed implementation as
-- long as its installed value is related to that implementation.
def provider (q : IR) : ContextRel := fun g h =>
  ∃ f u, g = [f] ∧ h = [] ∧ Returns [] q u ∧ Related (.fn .bit .bit) f u

theorem twiceApplied (q : IR) (b : Bool) :
    Link (provider q) (.app (.app twiceOpen (.v 0)) (.tag b.toNat []))
      (.app (.app twiceClosed q) (.tag b.toNat [])) .bit := by
  refine .app (.app (twice _) (.read ?_)) (.bit b)
  rintro _ _ ⟨f,u,rfl,rfl,h,r⟩
  exact ⟨f,u,rfl,h,r⟩

theorem identityReady :
    provider (.lam (.v 0)) [.closure (.v 0) []] [] := by
  refine ⟨_,.closure (.v 0) [],rfl,rfl,⟨1,?_⟩,?_⟩
  · intro n hn; cases n with
    | zero => omega
    | succ => rfl
  · rw [Related]
    exact ⟨_,_,_,_,rfl,rfl,fun x y r =>
      ⟨x,y,variableRead rfl (nonempty r).1,variableRead rfl (nonempty r).2,r⟩⟩

theorem twiceIdentity (b : Bool) :
    ∃ n, ∀ k, n ≤ k →
      run k [.closure (.v 0) []] (.app (.app twiceOpen (.v 0)) (.tag b.toNat [])) =
      run k [] (.app (.app twiceClosed (.lam (.v 0))) (.tag b.toNat [])) :=
  observed (twiceApplied _ b) identityReady
end Yuta.K95.Sim
