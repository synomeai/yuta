import Std

/-! A deterministic, terminating-run semantics. The heap is the owned fragment.
    Locations in environments are names, never proof of authority. -/
namespace OpenCore

inductive Op where | inc | spend | release

inductive T where
  | var (i : Nat)
  | unit
  | lam (body : T)
  | app (f x : T)
  | letE (x body : T)
  | pair (a b : T)
  | split (x body : T)
  | act (o : Op) (x : T)

inductive V where
  | unit
  | loc (p : Nat)
  | pair (a b : V)
  | clos (body : T) (env : List V)

abbrev Env := List V
abbrev H := Nat → Option Nat

def Join (a b c : H) := ∀ p, (a p = none ∧ c p = b p) ∨ (b p = none ∧ c p = a p)

def put (h : H) (p : Nat) (v : Option Nat) : H := fun q => if q = p then v else h q

inductive Change : Op → Nat → Option Nat → Prop where
  | inc : Change .inc n (some (n+1))
  | spend : Change .spend (n+1) (some n)
  | release : Change .release n none

inductive Eval : Env → H → T → V → H → Prop where
  | var : r[i]? = some v → Eval r h (.var i) v h
  | unit : Eval r h .unit .unit h
  | lam : Eval r h (.lam b) (.clos b r) h
  | app : Eval r h f (.clos b s) j → Eval r j x a k →
      Eval (a :: s) k b v l → Eval r h (.app f x) v l
  | bind : Eval r h x a j → Eval (a :: r) j b v k → Eval r h (.letE x b) v k
  | pair : Eval r h x a j → Eval r j y b k → Eval r h (.pair x y) (.pair a b) k
  | split : Eval r h x (.pair a b) j → Eval (a :: b :: r) j t v k →
      Eval r h (.split x t) v k
  | act : Eval r h x (.loc p) j → j p = some n → Change o n z →
      Eval r h (.act o x) .unit (put j p z)

variable {r : Env} {h j k f w : H} {t : T} {v : V}

theorem unique (e : Eval r h t v j) :
    ∀ {u k}, Eval r h t u k → v = u ∧ j = k := by
  induction e <;> intro u k e <;> cases e <;> grind [cases Change]

theorem update {p n z} (a : Join h f w) (b : h p = some n) :
    w p = some n ∧ Join (put h p z) f (put w p z) := by
  have c := a p
  constructor
  · grind
  intro q
  have d := a q
  unfold put
  grind

theorem locality (e : Eval r h t v j) :
    ∀ {w}, Join h f w → ∃ l, Eval r w t v l ∧ Join j f l := by
  induction e with
  | var a => exact fun a' => ⟨_,.var a,a'⟩
  | unit => exact fun a => ⟨_,.unit,a⟩
  | lam => exact fun a => ⟨_,.lam,a⟩
  | app _ _ _ i m n =>
    intro w a
    obtain ⟨_,b,c⟩ := i a
    obtain ⟨_,d,g⟩ := m c
    obtain ⟨_,p,q⟩ := n g
    exact ⟨_,.app b d p,q⟩
  | bind _ _ i m | pair _ _ i m | split _ _ i m =>
    intro w a
    obtain ⟨_,b,c⟩ := i a
    obtain ⟨_,d,g⟩ := m c
    first | exact ⟨_,.bind b d,g⟩ | exact ⟨_,.pair b d,g⟩ | exact ⟨_,.split b d,g⟩
  | act _ b c i =>
    intro w a
    obtain ⟨_,d,g⟩ := i a
    obtain ⟨p,q⟩ := update (z := _) g b
    exact ⟨_,.act d p c,q⟩

abbrev Pre := Env → H → Prop
abbrev Post := Env → V → H → Prop

def Valid (P : Pre) (t : T) (Q : Post) :=
  ∀ r h, P r h → ∃ v j, Eval r h t v j ∧ Q r v j

def Sep (A F : H → Prop) (w : H) := ∃ h f, Join h f w ∧ A h ∧ F f

theorem frame {P Q} (a : Valid P t Q) (F : Pre) :
    Valid (fun r => Sep (P r) (F r)) t (fun r v => Sep (Q r v) (F r)) := by
  rintro r w ⟨h,f,b,c,d⟩
  obtain ⟨v,j,e,q⟩ := a r h c
  obtain ⟨l,g,i⟩ := locality e b
  exact ⟨_,_,g,j,f,i,q,d⟩

/-- The intermediate contract remembers the actual bound value. -/
theorem cut {P Q R} {x b : T} (a : Valid P x Q)
    (c : ∀ r u j, Q r u j → ∃ v k, Eval (u :: r) j b v k ∧ R r v k) :
    Valid P (.letE x b) R := by
  intro r h p
  obtain ⟨u,j,e,q⟩ := a r h p
  obtain ⟨v,k,d,g⟩ := c r u j q
  exact ⟨_,_,.bind e d,g⟩

def Call (c a : V) (h : H) (v : V) (j : H) :=
  Eval [c,a] h (.app (.var 0) (.var 1)) v j

theorem beta {a b s} : Call (.clos b s) a h v j ↔ Eval (a :: s) h b v j := by
  constructor
  · intro e
    cases e with
    | app x y z => cases x; cases y; simp_all
  · exact fun e => .app (.var rfl) (.var rfl) e

/-- Any finite sequence of inputs from A. Each call must terminate,
    return an admissible result and leave every possible successor safe. -/
def Safe (c : V) (A B : V → Prop) : Nat → H → Prop
  | 0, _ => True
  | n+1, h => ∀ a, A a → (∃ v j, Call c a h v j) ∧
      ∀ v j, Call c a h v j → B v ∧ Safe c A B n j

def Stable (c : V) (A B : V → Prop) (I : H → Prop) :=
  ∀ h, I h → ∀ a, A a → ∃ v j, Call c a h v j ∧ B v ∧ I j

theorem invariant {c A B} :
    (∀ n, Safe c A B n h) ↔ ∃ I, I h ∧ Stable c A B I := by
  constructor
  · intro all
    refine ⟨fun j => ∀ n, Safe c A B n j,all,?_⟩
    intro j ok a ha
    obtain ⟨v,k,e⟩ := (ok 1 a ha).1
    exact ⟨_,_,e,((ok 1 a ha).2 v k e).1,fun n => ((ok (n+1) a ha).2 v k e).2⟩
  · rintro ⟨I,hi,s⟩ n
    induction n generalizing h with
    | zero => trivial
    | succ n ih =>
      intro a ha
      obtain ⟨v,k,e,b,i⟩ := s h hi a ha
      refine ⟨⟨_,_,e⟩,?_⟩
      intro u j d
      obtain ⟨rfl,rfl⟩ := unique e d
      exact ⟨b,ih i⟩

/-- Capture a private fragment now. Publish a callable result with the
    same invariant alongside a passive frame, regardless of its size. -/
theorem capture {P : Pre} {b : T} {A B : V → Prop}
    (body : ∀ r h, P r h → ∀ a, A a → ∃ v j, Eval (a :: r) h b v j ∧ B v ∧ P r j)
    (F : Pre) :
    Valid (fun r => Sep (P r) (F r)) (.lam b)
      (fun r c h => Sep (P r) (F r) h ∧ ∀ n, Safe c A B n h) := by
  intro r h p
  refine ⟨_,_,.lam,p,invariant.mpr ⟨Sep (P r) (F r),p,?_⟩⟩
  rintro w ⟨j,f,d,g,l⟩ a ha
  obtain ⟨v,k,e,ok,i⟩ := body r j g a ha
  obtain ⟨_,u,y⟩ := locality e d
  exact ⟨_,_,beta.mpr u,ok,k,f,y,i,l⟩

def U (v : V) := v = .unit
def worker (o : Op) (p : Nat) : V := .clos (.act o (.var 1)) [.loc p]
abbrev Times (o : Op) (p n : Nat) (h : H) := Safe (worker o p) U U n h

theorem step {o p n z} (a : h p = some n) (b : Change o n z) :
    Call (worker o p) .unit h .unit (put h p z) :=
  beta.mpr (.act (.var rfl) a b)

theorem enabled {o p u} (a : Call (worker o p) .unit h u j) :
    ∃ n z, h p = some n ∧ Change o n z := by
  cases beta.mp a with
  | act x y z => cases x; simp_all; exact ⟨_,z⟩

theorem next {o p n z m} (a : h p = some n) (b : Change o n z) :
    Times o p (m+1) h ↔ Times o p m (put h p z) := by
  have e := step a b
  constructor
  · exact fun h => ((h .unit rfl).2 _ _ e).2
  · intro ok x hx
    cases hx
    refine ⟨⟨_,_,e⟩,?_⟩
    intro v j d
    obtain ⟨rfl,rfl⟩ := unique e d
    exact ⟨rfl,ok⟩

theorem forever {p} : (∀ n, Times .inc p n h) ↔ h p ≠ none := by
  constructor
  · intro ok
    obtain ⟨_,_,e⟩ := (ok 1 .unit rfl).1
    obtain ⟨_,_,a,_⟩ := enabled e
    simp [a]
  · intro a
    apply invariant.mpr
    refine ⟨fun j => j p ≠ none,a,?_⟩
    intro j l x hx
    cases hx
    cases e : j p with
    | none => contradiction
    | some n => exact ⟨_,_,step e .inc,rfl,by simp [put]⟩

def TwoParts (c : V) (h : H) :=
  ∃ j k, Join j k h ∧ Safe c U U 1 j ∧ Safe c U U 1 k

theorem noSplit (p : Nat) : ¬ TwoParts (worker .inc p) h := by
  rintro ⟨j,k,d,a,b⟩
  obtain ⟨_,_,x⟩ := (a .unit rfl).1
  obtain ⟨_,_,y⟩ := (b .unit rfl).1
  obtain ⟨_,_,i,_⟩ := enabled x
  obtain ⟨_,_,l,_⟩ := enabled y
  have := d p
  grind

theorem countdown {p m} (a : h p = some m) (n : Nat) :
    Times .spend p n h ↔ n ≤ m := by
  induction n generalizing h m with
  | zero => exact iff_of_true trivial (Nat.zero_le _)
  | succ n ih =>
    cases m with
    | zero =>
      constructor
      · intro ok
        obtain ⟨_,_,e⟩ := (ok .unit rfl).1
        obtain ⟨_,_,b,c⟩ := enabled e
        cases c; grind
      · omega
    | succ m =>
      rw [next a .spend,ih (m := m) (by simp [put]),Nat.succ_le_succ_iff]

def stock (m : Nat) : H := fun _ => some m

theorem noCutoff (n : Nat) :
    Times .spend 0 n (stock n) ∧ ¬ Times .spend 0 (n+1) (stock n) := by
  rw [countdown (p := 0) (h := stock n) (m := n) rfl, countdown (p := 0) (h := stock n) (m := n) rfl]
  omega

/-- Even when only success can be observed, an exact interface for
    unrestricted numbers of calls must retain the full counter. -/
theorem noFinite (b : Nat) (code : Nat → Fin b)
    (ok : ∀ x y, code x = code y → ∀ n,
      Times .spend 0 n (stock x) ↔ Times .spend 0 n (stock y)) : False := by
  classical
  have inj : Function.Injective code := by
    intro x y e
    have h (n) := ok x y e n
    simp only [countdown (p := 0) (h := stock x) (m := x) rfl,
      countdown (p := 0) (h := stock y) (m := y) rfl] at h
    specialize h x
    have g := ok x y e y
    rw [countdown (p := 0) (h := stock x) (m := x) rfl, countdown (p := 0) (h := stock y) (m := y) rfl] at g
    omega
  let decode (i : Fin b) := if h : ∃ x, code x = i then h.choose else 0
  have left (n) : decode (code n) = n := by
    have h : ∃ x, code x = code n := ⟨n,rfl⟩
    unfold decode
    rw [dite_eq_left h]
    exact inj h.choose_spec
  let xs := (List.finRange b).map decode
  have mem (n) : n ∈ xs := List.mem_map.mpr ⟨code n,by simp,left n⟩
  have : ∀ n ∈ xs, n ≤ xs.sum := by
    suffices ∀ l : List Nat, ∀ n ∈ l, n ≤ l.sum from this xs
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro n hn
      simp at hn ⊢
      rcases hn with rfl|h
      · omega
      · have := ih n h; omega
  exact Nat.not_succ_le_self _ (this _ (mem (xs.sum + 1)))

/-- Evaluating once and duplicating the value, versus duplicating the computation. -/
def drop0 : T := .act .release (.var 0)
theorem letGap {p n} (a : h p = some n) :
    Eval [.loc p] h (.letE drop0 (.pair (.var 0) (.var 0))) (.pair .unit .unit) (put h p none) ∧
    ¬ ∃ v j, Eval [.loc p] h (.pair drop0 drop0) v j := by
  have d : Eval [.loc p] h drop0 .unit (put h p none) := .act (.var rfl) a .release
  refine ⟨.bind d (.pair (.var rfl) (.var rfl)),?_⟩
  rintro ⟨_,_,e⟩
  cases e with
  | pair x y =>
    obtain ⟨rfl,rfl⟩ := unique d x
    cases y with
    | act z g _ => cases z; simp_all [put]

/-! A family of opaque callbacks. The client may invoke any finite list
of indices, including repeats. The only observation is total success.
Each callback releases a captured cell and returns unit. -/
namespace Family
variable {I : Type} {p q : I → Nat}

def run (p : I → Nat) : List I → H → Prop
  | [], _ => True
  | i :: is, h => ∃ v j, Call (worker .release (p i)) .unit h v j ∧ run p is j

theorem cons (i : I) (is : List I) :
    run p (i :: is) h ↔ h (p i) ≠ none ∧ run p is (put h (p i) none) := by
  constructor
  · rintro ⟨v,j,e,l⟩
    obtain ⟨_,_,a,_⟩ := enabled e
    obtain ⟨_,rfl⟩ := unique (step a .release) e
    exact ⟨by simp [a],l⟩
  · rintro ⟨g,l⟩
    cases e : h (p i) with
    | none => contradiction
    | some n => exact ⟨_,_,step e .release,l⟩

/-- The public information is a partial equivalence relation. Dead
    endpoints have empty rows and columns, even if they alias. -/
def shared (p : I → Nat) (h : H) (i j : I) :=
  h (p i) ≠ none ∧ p i = p j

theorem test (i j : I) :
    shared p h i j ↔ run p [i] h ∧ run p [j] h ∧ ¬ run p [i,j] h := by
  simp only [cons,run.eq_1,put,shared]
  grind

theorem residual (i j k : I) :
    shared p (put h (p i) none) j k ↔ shared p h j k ∧ ¬ shared p h j i := by
  unfold shared put
  grind

theorem exactInterface :
    (∀ xs, run p xs h ↔ run q xs k) ↔ shared p h = shared q k := by
  constructor
  · intro e
    funext i j
    exact propext (by rw [test,test,e,e,e])
  · intro e xs
    induction xs generalizing h k with
    | nil => simp [run]
    | cons i xs ih =>
      have d : shared p (put h (p i) none) = shared q (put k (q i) none) := by
        funext a b
        exact propext (by rw [residual,residual,e])
      have l := congrFun (congrFun e i) i
      simp only [shared,and_true] at l
      rw [cons,cons,ih d,l]

theorem singlesFail :
    (∀ i : Bool, run (fun _ => 0) [i] (stock 0) ∧ run Bool.toNat [i] (stock 0)) ∧
    ¬ run (fun _ => 0) [false,true] (stock 0) ∧ run Bool.toNat [false,true] (stock 0) := by
  simp [cons,run.eq_1,stock,put]

end Family

namespace Family
variable {I : Type} {p : I → Nat}

/-- Check using only the observed interface. For a finite family this
    table can be materialized once, without exposing any address. -/
def check (table : I → I → Bool) : List I → Bool
  | [] => true
  | i :: is => table i i && check (fun j k => table j k && !table j i) is

def observe (p : I → Nat) (h : H) (i j : I) : Bool :=
  decide (h (p i) ≠ none ∧ p i = p j)

theorem checked (xs : List I) : check (observe p h) xs = true ↔ run p xs h := by
  induction xs generalizing h with
  | nil => simp [check,run]
  | cons i xs ih =>
    have d : (fun j k => observe p h j k && !observe p h j i) =
        observe p (put h (p i) none) := by
      funext j k
      apply Bool.eq_iff_iff.mpr
      simp [observe,put]
      grind
    rw [check,d,Bool.and_eq_true,ih,cons]
    simp [observe]

#guard check (observe (fun _ : Bool => 0) (stock 0)) [false,true] == false
#guard check (observe Bool.toNat (stock 0)) [false,true]
end Family

/-! Escaping results. A factory which does nothing on every call can
return two closures that each work alone, but cannot both be used. -/
def child (p : Nat) : V := .clos (.act .release (.var 2)) [.unit,.loc p]
def factory (p : Nat) : V := .clos (.lam (.act .release (.var 2))) [.loc p]

theorem make (p : Nat) : Call (factory p) .unit h (child p) h := beta.mpr .lam

theorem escape {p n} (a : h p = some n) :
    (∀ m, Safe (factory p) U (fun v => v = child p) m h) ∧
    Call (child p) .unit h .unit (put h p none) ∧
    ¬ ∃ u j v k, Call (child p) .unit h u j ∧ Call (child p) .unit j v k := by
  have d : Call (child p) .unit h .unit (put h p none) := beta.mpr (.act (.var rfl) a .release)
  refine ⟨invariant.mpr ⟨fun k => k = h,rfl,?_⟩,d,?_⟩
  · rintro j rfl x hx
    cases hx
    exact ⟨_,_,make p,rfl,rfl⟩
  · rintro ⟨_,_,_,_,e,g⟩
    obtain ⟨rfl,rfl⟩ := unique d e
    cases beta.mp g with
    | act z l _ => cases z; simp_all [put]


/-- The caller supplies an argument fragment. The provider recovers its
private invariant and transfers a disjoint result fragment to the caller. -/
def Offers (c : V) (I : H → Prop) (A B : V → H → Prop) :=
  ∀ i a x w, I i → A a x → Join i x w →
    ∃ v j, Call c a w v j ∧ Sep I (B v) j

/-- A client can use the returned value in isolation while keeping the
provider ready. The client's code need not know the private invariant. -/
theorem useResult {c I A B a i x b} {Q : V → H → Prop}
    (s : Offers c I A B) (hi : I i) (ha : A a x) (d : Join i x w)
    (client : ∀ v y, B v y → ∃ u z, Eval [v] y b u z ∧ Q u z) :
    ∃ v j u l, Call c a w v j ∧ Eval [v] j b u l ∧ Sep I (Q u) l := by
  obtain ⟨v,j,e,k,y,g,hk,hy⟩ := s i a x w hi ha d
  obtain ⟨u,z,r,q⟩ := client v y hy
  have sym : Join y k j := fun p => (g p).symm
  obtain ⟨l,t,m⟩ := locality r sym
  exact ⟨_,_,_,_,e,t,k,z,fun p => (m p).symm,hk,q⟩

def empty : H := fun _ => none
def trivialArg (a : V) (x : H) := a = .unit ∧ x = empty
def callable (v : V) (y : H) := ∃ u j, Call v .unit y u j

theorem childNeeds {p} (ok : callable (child p) h) : h p ≠ none := by
  obtain ⟨u,j,e⟩ := ok
  cases beta.mp e with
  | act z l _ => cases z; simp_all

theorem rejectsEscape (p : Nat) (I : H → Prop) (a : I h) :
    ¬ Offers (factory p) I trivialArg callable := by
  intro s
  have produce (i) (hi : I i) : ∃ k, I k ∧ k p = none ∧ i p ≠ none := by
    obtain ⟨v,j,e,k,y,g,hk,hy⟩ :=
      s i .unit empty i hi ⟨rfl,rfl⟩ (fun _ => .inr ⟨rfl,rfl⟩)
    obtain ⟨rfl,rfl⟩ := unique (make p) e
    have n := childNeeds hy
    have := g p
    exact ⟨k,hk,by grind⟩
  obtain ⟨k,hk,n,_⟩ := produce h a
  obtain ⟨_,_,_,m⟩ := produce k hk
  exact m n

/-- A positive witness. The incrementer retains its cell and hands out
only unit with the empty fragment. -/
theorem retained (p : Nat) :
    Offers (worker .inc p) (fun i => i p ≠ none) trivialArg trivialArg := by
  rintro i a x w hi ⟨rfl,rfl⟩ d
  have e := d p
  have l : w p ≠ none := by grind
  cases n : w p with
  | none => contradiction
  | some m =>
    exact ⟨_,_,step n .inc,_,empty,fun _ => .inr ⟨rfl,rfl⟩,
      by simp [put],rfl,rfl⟩


/-- Substitution of evaluated arguments into the captured environment,
including the left-to-right evaluation of both open subterms. -/
theorem applyValue {c a : V} {x y : T} {l : H}
    (ef : Eval r h x c j) (ea : Eval r j y a k) :
    Eval r h (.app x y) v l ↔ Call c a k v l := by
  constructor
  · intro e
    cases e with
    | app d g u =>
      obtain ⟨rfl,rfl⟩ := unique ef d
      obtain ⟨rfl,rfl⟩ := unique ea g
      exact beta.mpr u
  · intro e
    cases e with
    | app d g u =>
      cases d
      cases g
      simp_all
      exact .app ef ea u

/-- A rule for applying separately verified open terms. The argument can
depend on the environment and must preserve the function's private state. -/
theorem application {P M : Pre} {x y : T} {I : Env → H → Prop}
    {A B : Env → V → H → Prop}
    (fn : Valid P x (fun r c j => Offers c (I r) (A r) (B r) ∧ Sep (I r) (M r) j))
    (arg : Valid M y A) :
    Valid P (.app x y) (fun r v => Sep (I r) (B r v)) := by
  intro r h hp
  obtain ⟨c,j,ef,s,i,m,d,hi,hm⟩ := fn r h hp
  obtain ⟨a,z,ea,ha⟩ := arg r m hm
  have sym : Join m i j := fun p => (d p).symm
  obtain ⟨k,g,l⟩ := locality ea sym
  obtain ⟨v,w,e,q⟩ := s i a z k hi ha (fun p => (l p).symm)
  exact ⟨_,_,(applyValue ef g).mpr e,q⟩

end OpenCore
