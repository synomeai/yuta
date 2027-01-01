import Yuta.Kernel_CompositionOrigin_Telescope

/-! Independent experiment. The observable result includes the witness
and final state. Only primitive transitions require a locality proof.
No kernel imports, substitution constructor or transport postulate. -/
namespace Binding.Derived
open CompositionOrigin.Telescope

abbrev Join (H : Type) := H → H → H → Prop
variable {H G D E X : Type} {J : Join H}

structure Op (J : Join H) (X : Type) where
  run : H → Option (X × H)
  localize : ∀ h x k f w, run h = some (x,k) → J h f w →
    ∃ l, run w = some (x,l) ∧ J k f l

abbrev Result {G : Type} (A : G → Type) (B : Sigma A → Type) (g : G) :=
  (x : A g) × B ⟨g,x⟩

inductive Prog (J : Join H) : (G : Type) → (G → Type) → Type 1 where
  | ret {G : Type} {A : G → Type} (x : ∀ g, A g) : Prog J G A
  | ask {G : Type} {A : G → Type} (o : ∀ g, Op J (A g)) : Prog J G A
  | bind {G : Type} {A : G → Type} {B : Sigma A → Type}
      (a : Prog J G A) (b : Prog J (Sigma A) B) : Prog J G (Result A B)

variable {A : G → Type} {B : Sigma A → Type}

def eval : {G : Type} → {A : G → Type} → Prog J G A → (g : G) → H → Option (A g × H)
  | _, _, .ret x, g, h => some (x g,h)
  | _, _, .ask o, g, h => (o g).run h
  | _, _, .bind a b, g, h => (eval a g h).bind fun (x,j) =>
      (eval b ⟨g,x⟩ j).map fun (y,k) => (⟨x,y⟩,k)

/-- Relational resource composition. The intermediate heap and type
index come from the same transition, even when the argument reads H. -/
def Trace : {G : Type} → {A : G → Type} → Prog J G A → (g : G) → H → A g → H → Prop
  | _, _, .ret x, g, h, v, k => v = x g ∧ k = h
  | _, _, .ask o, g, h, v, k => (o g).run h = some (v,k)
  | _, _, .bind a b, g, h, v, k =>
    ∃ j, Trace a g h v.1 j ∧ Trace b ⟨g,v.1⟩ j v.2 k

theorem exactTrace (p : Prog J G A) (g : G) (h : H) (v : A g) (k : H) :
    eval p g h = some (v,k) ↔ Trace p g h v k := by
  induction p generalizing h k with
  | ret => simp [eval,Trace,eq_comm]
  | ask => rfl
  | bind a b i l =>
    obtain ⟨x,y⟩ := v
    rw [eval,Trace]
    constructor
    · intro e
      obtain ⟨⟨u,j⟩,a',e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨z,m⟩,b',e⟩ := Option.map_eq_some_iff.mp e
      cases e
      exact ⟨j,(i ..).mp a',(l ..).mp b'⟩
    · rintro ⟨j,a',b'⟩
      simp [(i ..).mpr a',(l ..).mpr b']

theorem frame (p : Prog J G A) (g : G) (h : H) (v : A g) (k f w : H)
    (e : Trace p g h v k) (z : J h f w) : ∃ l, Trace p g w v l ∧ J k f l := by
  induction p generalizing h k w with
  | ret =>
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨w,⟨rfl,rfl⟩,z⟩
  | ask o => exact (o g).localize _ _ _ _ _ e z
  | bind a b i l =>
    obtain ⟨j,u,r⟩ := e
    obtain ⟨j',u',z'⟩ := i _ _ _ _ _ u z
    obtain ⟨k',r',z''⟩ := l _ _ _ _ _ r z'
    exact ⟨k',⟨j',u',r'⟩,z''⟩

def walk {D G : Type} {A : G → Type} (s : D → G) : Prog J G A → Prog J D (A ∘ s)
  | .ret x => .ret (fun d => x (s d))
  | .ask o => .ask (fun d => o (s d))
  | .bind a b => .bind (walk s a) (walk (keep s _) b)

theorem natural (p : Prog J G A) (s : D → G) (d : D) (h : H) :
    eval (walk s p) d h = eval p (s d) h := by
  induction p generalizing D h with
  | ret | ask => rfl
  | bind a b i l =>
    simp only [walk,eval,i,l]
    rfl

theorem identity (p : Prog J G A) : walk id p = p := by
  induction p <;> simp only [walk,Function.comp_id] <;> congr

theorem fusion (p : Prog J G A) (s : D → G) (r : E → D) :
    walk r (walk s p) = walk (s ∘ r) p := by
  induction p generalizing D E with
  | ret | ask => rfl
  | bind a b i l => simp only [walk,i,l]; rfl

def link (t : Tel G) (c : Col D t) (a : Prog J D (A ∘ read t c)) (b : Prog J (Sigma A) B) :
    Prog J D (Result A B ∘ read t c) :=
  .bind (B := B ∘ keep (read t c) A) a (walk (keep (read t c) A) b)

def suspend (p : Prog J G A) (g : G) : Op J (A g) where
  run := eval p g
  localize h v k f w e z := by
    obtain ⟨l,r,m⟩ := frame p g h v k f w ((exactTrace ..).mp e) z
    exact ⟨l,(exactTrace ..).mpr r,m⟩

def wp (a : Op J X) (Q : X → H → Prop) (h : H) :=
  ∃ x k, a.run h = some (x,k) ∧ Q x k

abbrev Safe (p : Prog J G A) (g : G) (h : H) (Q : A g → H → Prop) :=
  wp (suspend p g) Q h

/-- Equivalence for every postcondition on the dependent pair and
residual resources. Neither side presupposes a successful execution. -/
theorem fundamental (t : Tel G) (c : Col D t) (a : Prog J D (A ∘ read t c))
    (b : Prog J (Sigma A) B) (d : D) (h : H)
    (Q : Result A B (read t c d) → H → Prop) :
    Safe (link t c a b) d h Q ↔
    ∃ x j y k, Trace a d h x j ∧ Trace b ⟨read t c d,x⟩ j y k ∧ Q ⟨x,y⟩ k := by
  have step (x : A (read t c d)) (y : B ⟨read t c d,x⟩) (j k : H) :
      Trace (walk (keep (read t c) A) b) ⟨d,x⟩ j y k ↔
      Trace b ⟨read t c d,x⟩ j y k := by
    rw [← exactTrace,← exactTrace,natural]
  constructor
  · rintro ⟨⟨x,y⟩,k,e,q⟩
    obtain ⟨j,u,v⟩ := (exactTrace ..).mp e
    exact ⟨x,j,y,k,u,(step ..).mp v,q⟩
  · rintro ⟨x,j,y,k,u,v,q⟩
    have e : Trace (link t c a b) d h ⟨x,y⟩ k := ⟨j,u,(step ..).mpr v⟩
    exact ⟨_,_,(exactTrace ..).mpr e,q⟩

/-- Framing follows from the primitive operations, for every successful run. -/
theorem safe_iff_frame (p : Prog J G A) (g : G) (h : H) (Q : A g → H → Prop) :
    Safe p g h Q ↔ ∃ v k, eval p g h = some (v,k) ∧ Q v k ∧
      ∀ f w, J h f w → ∃ l, eval p g w = some (v,l) ∧ J k f l :=
  ⟨fun ⟨v,k,e,q⟩ => ⟨v,k,e,q,fun f w => (suspend p g).localize h v k f w e⟩,
   fun ⟨v,k,e,q,_⟩ => ⟨v,k,e,q⟩⟩

abbrev PiTy (J : Join H) (A : G → Type) (B : Sigma A → Type) (g : G) :=
  ∀ x : A g, Op J (B ⟨g,x⟩)

def lam (b : Prog J (Sigma A) B) (g : G) : PiTy J A B g :=
  fun x => suspend b ⟨g,x⟩

def app (f : ∀ g, PiTy J A B g) (x : ∀ g, A g) :
    Prog J G (fun g => B ⟨g,x g⟩) := .ask fun g => f g (x g)

theorem beta (b : Prog J (Sigma A) B) (x : ∀ g, A g) (g : G) (h : H) :
    eval (app (A := A) (B := B) (lam b) x) g h =
      eval (walk (fun d => ⟨d,x d⟩) b) g h := by
  rw [natural]
  rfl

/-- A term's effect cannot be recovered from its returned value. -/
def plus : Join Nat := fun h f w => w = h + f
def emit {X : Type} (refund : Bool) (x : X) : Op plus X where
  run h := if h = 0 then none else some (x,if refund then h else h-1)
  localize := by
    intro h y k f w e z
    change w = h + f at z
    subst w
    split at e
    · contradiction
    · cases e
      refine ⟨_,ite_eq_right (by omega),?_⟩
      unfold plus
      split <;> omega

def debit : Prog plus Unit (fun _ => Unit) := .ask fun _ => emit false ()
def twice := Prog.bind (B := fun _ => Unit) debit (walk Sigma.fst debit)
def once := Prog.bind (B := fun _ => Unit) debit (.ret Sigma.snd)

theorem duplication :
    (eval once () 1).isSome = true ∧ eval twice () 1 = none ∧
    (eval once () 2).map Prod.fst = (eval twice () 2).map Prod.fst ∧
    (eval once () 2).map Prod.snd ≠ (eval twice () 2).map Prod.snd := by
  exact ⟨rfl,rfl,rfl,by decide +revert⟩


theorem point (p : Prog J G A) (g : G) (h : H) (x : A g) (k : H) :
    Safe p g h (fun v l => v = x ∧ l = k) ↔ eval p g h = some (x,k) := by
  constructor
  · rintro ⟨_,_,e,rfl,rfl⟩
    exact e
  · exact fun e => ⟨x,k,e,rfl,rfl⟩

/-- Completeness of the observation family, including failure. A
candidate implementation need not have the syntax of the constructed link. -/
theorem characterized (t : Tel G) (c : Col D t) (a : Prog J D (A ∘ read t c))
    (b : Prog J (Sigma A) B) (p : Prog J D (Result A B ∘ read t c)) :
    eval p = eval (link t c a b) ↔
    ∀ d h Q, Safe p d h Q ↔
      ∃ x j y k, Trace a d h x j ∧ Trace b ⟨read t c d,x⟩ j y k ∧ Q ⟨x,y⟩ k := by
  constructor
  · intro e d h Q
    rw [← fundamental t c a b d h Q]
    simp only [Safe, wp, suspend, e]
  · intro test
    funext d h
    have iffAt (v : Result A B (read t c d)) (k : H) :
        eval p d h = some (v,k) ↔ eval (link t c a b) d h = some (v,k) := by
      rw [← point,← point,test,fundamental]
    cases e : eval p d h with
    | some z => exact ((iffAt z.1 z.2).mp e).symm
    | none =>
      cases z : eval (link t c a b) d h with
      | none => rfl
      | some r =>
        have m := (iffAt r.1 r.2).mpr z
        rw [e] at m
        cases m

end Binding.Derived
