import YutaRun.Direct

namespace InductiveReview
open YutaRun Direct Meaning
variable {d : Decl} {A B C : Type}

-- Positions, not sets of values: distinct siblings must remain distinguishable.
abbrev Pos (d : Decl) (j : Tag d) := Fin (row d j).length
abbrev At (d : Decl) (j : Tag d) (b : Field) :=
  {i : Pos d j // (row d j).get i = b}
abbrev Data (d : Decl) (j : Tag d) := At d j .param
abbrev Kid (d : Decl) (j : Tag d) := At d j .child

inductive Tree (d : Decl) (A : Type) where
  | roll (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A)

inductive Below (d : Decl) (A : Type) : Tree d A → Tree d A → Prop where
  | edge {j a k} (i : Kid d j) : Below d A (k i) (.roll j a k)

theorem structural (d : Decl) (A : Type) : WellFounded (Below d A) := by
  constructor
  intro t
  induction t with
  | roll j a k ih =>
    constructor
    intro x e
    cases e with
    | edge i => exact ih i

abbrev Algebra (d : Decl) (A B : Type) :=
  (j : Tag d) → (Data d j → A) → (Kid d j → B) → B

def fold (alg : Algebra d A B) : Tree d A → B
  | .roll j a k => alg j a (fun i => fold alg (k i))

theorem unique (alg : Algebra d A B) (f : Tree d A → B)
    (eq : ∀ j a k, f (.roll j a k) = alg j a (fun i => f (k i))) :
    f = fold alg := by
  funext t
  induction t with
  | roll j a k ih => rw [eq,fold,funext ih]

theorem transfer (p : Algebra d A B) (q : Algebra d A C) (R : B → C → Prop)
    (step : ∀ j a b c, (∀ i, R (b i) (c i)) → R (p j a b) (q j a c))
    (t : Tree d A) : R (fold p t) (fold q t) := by
  induction t with
  | roll j a k ih => rw [fold,fold]; exact step _ _ _ _ ih

-- Elimination in the metatheory. Whether a motive is erased is a
-- separate obligation for a linear implementation.
def elim (M : Tree d A → Sort u)
    (step : ∀ j a k, (∀ i, M (k i)) → M (.roll j a k)) : ∀ t, M t
  | .roll j a k => step j a k fun i => elim M step (k i)

def inspect (op : ∀ j, (Data d j → A) → (Kid d j → Tree d A) → B) : Tree d A → B
  | .roll j a k => op j a k

theorem inspectViaElim (op : ∀ j, (Data d j → A) → (Kid d j → Tree d A) → B) :
    inspect op = elim (fun _ => B) (fun j a k _ => op j a k) := by
  funext t; cases t; rfl

theorem foldViaElim (alg : Algebra d A B) :
    fold alg = elim (fun _ => B) (fun j a _ r => alg j a r) := by
  funext t
  induction t with
  | roll j a k ih => rw [fold,elim,funext ih]

abbrev Payload (P : Value → Prop) := {x : Value // P x ∧ live x = true}

def cells {P : Value → Prop} (j : Tag d) (a : Data d j → Payload P)
    (k : Kid d j → Value) (i : Pos d j) : Value :=
  match h : (row d j).get i with
  | .param => (a ⟨i,h⟩).val
  | .child => k ⟨i,h⟩

def vm (d : Decl) (P : Value → Prop) : Algebra d (Payload P) Value :=
  fun j a k => node d j (List.ofFn (cells j a k))

private theorem indexMem {xs : List Value} (j : Tag d)
    (len : xs.length = (row d j).length) (i : Pos d j) :
    ((row d j).get i, xs[i.val]'(by rw [len]; exact i.isLt)) ∈ (row d j).zip xs := by
  have h : i.val < ((row d j).zip xs).length := by simp [len,i.isLt]
  simpa [List.getElem_zip] using List.getElem_mem h

variable {P : Value → Prop}
private theorem member {j : Tag d} {a : Data d j → Payload P} {k : Kid d j → Value}
    {b : Field} {v} (h : (b,v) ∈ (row d j).zip (List.ofFn (cells j a k))) :
    ∃ i : At d j b, cells j a k i.val = v := by
  obtain ⟨⟨i,hi⟩,e⟩ := List.mem_iff_get.mp h
  have lt : i < (row d j).length := by simpa using hi
  simp only [List.get_eq_getElem,List.getElem_zip,List.getElem_ofFn,Prod.mk.injEq] at e
  exact ⟨⟨⟨i,lt⟩,e.1⟩,e.2⟩

theorem encoded (t : Tree d (Payload P)) : Built d P (fold (vm d P) t) := by
  induction t with
  | roll j a k ih =>
    rw [fold]
    refine Built.make j _ (List.length_ofFn) ?_ ?_
    · intro v h
      obtain ⟨⟨i,b⟩,rfl⟩ := member h
      simp only [cells]
      split
      · exact (a _).property
      · rename_i w; cases b.symm.trans w
    · intro v h
      obtain ⟨⟨i,b⟩,rfl⟩ := member h
      simp only [cells]
      split
      · rename_i w; cases b.symm.trans w
      · exact ih _

theorem decoded {v} (h : Built d P v) : ∃ t, fold (vm d P) t = v := by
  induction h with
  | make j xs len payload kids ih =>
    let get : Pos d j → Value := fun i => xs[i.val]'(by rw [len]; exact i.isLt)
    have atPos (b : Field) (i : At d j b) : (b,get i.val) ∈ (row d j).zip xs := by
      have e := indexMem j len i.val
      rw [i.property] at e
      exact e
    let a : Data d j → Payload P := fun i => ⟨_,payload _ (atPos .param i)⟩
    have ex (i : Kid d j) := ih _ (atPos .child i)
    let k := fun i => Classical.choose (ex i)
    refine ⟨.roll j a k,?_⟩
    rw [fold]
    unfold vm
    apply congrArg (node d j)
    apply List.ext_getElem (by rw [List.length_ofFn,len])
    intro i hi hx
    rw [List.getElem_ofFn]
    unfold cells
    split
    · rfl
    · exact Classical.choose_spec (ex _)

theorem corresponds (v : Value) : Built d P v ↔ ∃ t, fold (vm d P) t = v := by
  refine ⟨decoded,?_⟩
  rintro ⟨t,rfl⟩
  exact encoded t

theorem faithful {t u : Tree d (Payload P)} (h : fold (vm d P) t = fold (vm d P) u) :
    t = u := by
  induction t generalizing u with
  | roll j a k ih =>
    cases u with
    | roll l b f =>
      rw [fold,fold] at h
      unfold vm at h
      obtain ⟨rfl,fields⟩ := Direct.injective h
      have each (i : Pos d j) := congrArg (fun vs : List Value => vs[i.val]?) fields
      have atIndex (i : Pos d j) :
          cells j a (fun q => fold (vm d P) (k q)) i =
          cells j b (fun q => fold (vm d P) (f q)) i := by
        have e := each i
        simp [i.isLt] at e
        exact e
      have ea : a = b := by
        funext i
        apply Subtype.ext
        have e := atIndex i.val
        unfold cells at e
        split at e
        · exact e
        · rename_i w; cases i.property.symm.trans w
      have ek : k = f := by
        funext i
        apply ih i
        have e := atIndex i.val
        unfold cells at e
        split at e
        · rename_i w; cases i.property.symm.trans w
        · exact e
      rw [ea,ek]

theorem childIff (x t : Tree d (Payload P)) :
    Direct.Child d (fold (vm d P) x) (fold (vm d P) t) ↔ Below d _ x t := by
  cases t with
  | roll j a k =>
    constructor
    · rintro ⟨l,ys,e,mem⟩
      rw [fold] at e
      obtain ⟨rfl,rfl⟩ := Direct.injective e
      obtain ⟨i,eq⟩ := member mem
      unfold cells at eq
      split at eq
      · rename_i w; cases i.property.symm.trans w
      · have same : k i = x := faithful eq
        rw [← same]; exact .edge i
    · intro h
      cases h with
      | edge i =>
        rw [fold]
        refine ⟨j,_,rfl,?_⟩
        have mem := indexMem (xs := List.ofFn (cells j a (fun q => fold (vm d P) (k q))))
          j List.length_ofFn i.val
        rw [i.property,List.getElem_ofFn] at mem
        unfold cells at mem
        split at mem
        · rename_i w; cases i.property.symm.trans w
        · exact mem

-- A representation owes faithful construction, and exposes only its image.
structure Encoding (d : Decl) (A B : Type) where
  build : Algebra d A B
  separate : ∀ {x y}, fold build x = fold build y → x = y

def machine (d : Decl) (P : Value → Prop) : Encoding d (Payload P) Value :=
  ⟨vm d P,faithful⟩

def Realizes (e : Encoding d A B) (spec : Algebra d A C) (run : B → C) :=
  ∀ t, run (fold e.build t) = fold spec t

theorem localLaw (e : Encoding d A B) (spec : Algebra d A C) (run : B → C) :
    Realizes e spec run ↔ ∀ j a (k : Kid d j → Tree d A),
      run (e.build j a (fun i => fold e.build (k i))) =
      spec j a (fun i => run (fold e.build (k i))) := by
  constructor
  · intro h j a k
    have eq := h (.roll j a k)
    rw [fold,fold] at eq
    rw [eq]
    exact congrArg (spec j a) (funext fun i => (h (k i)).symm)
  · intro h
    exact congrFun (unique spec (run ∘ fold e.build) (by
      intro j a k; simp only [Function.comp_apply,fold]; exact h j a k))

theorem exchange {D : Type} {e : Encoding d A B} {f : Encoding d A D}
    {spec : Algebra d A C} {r : B → C} {s : D → C}
    (left : Realizes e spec r) (right : Realizes f spec s) (t : Tree d A) :
    r (fold e.build t) = s (fold f.build t) := (left t).trans (right t).symm

-- An induction rule over generated values alone cannot create arbitrary folds.
theorem collapsed : ¬ ∃ f : Unit → Nat, f () = 0 ∧ ∀ x, f x = f x + 1 := by
  rintro ⟨f,_,h⟩; have := h (); omega

-- A concrete extension must tie local steps to the very same VM code.
-- The local proof may use results only for immediate children.
def Executes (op : Code) (x y : Value) :=
  Runs [x] (.app op (.slot 0)) y

structure Certificate (d : Decl) (P : Value → Prop) (C : Type) where
  spec : Algebra d (Payload P) C
  code : Code
  represents : C → Value → Prop
  step : ∀ (j : Tag d) (a : Data d j → Payload P) (k : Kid d j → Tree d (Payload P)),
    (∀ i, ∃ v, Executes code (fold (vm d P) (k i)) v ∧ represents (fold spec (k i)) v) →
    ∃ y, Executes code (fold (vm d P) (.roll j a k)) y ∧
      represents (spec j a (fun i => fold spec (k i))) y

theorem certified (c : Certificate d P C) (t : Tree d (Payload P)) :
    ∃ y, Executes c.code (fold (vm d P) t) y ∧ c.represents (fold c.spec t) y := by
  induction t with
  | roll j a k ih =>
    obtain ⟨y,run,ok⟩ := c.step j a k ih
    exact ⟨y,run,by rw [fold]; exact ok⟩

theorem atBoundary (c : Certificate d P C) {x : Value} (h : Built d P x) :
    ∃ t y, fold (vm d P) t = x ∧ c.represents (fold c.spec t) y ∧
      ∃ fuel, ∀ k ≥ fuel, eval k [x] (.app c.code (.slot 0)) = .ok y := by
  obtain ⟨t,rfl⟩ := decoded h
  obtain ⟨y,r,e⟩ := certified c t
  exact ⟨t,y,rfl,e,Meaning.Runs.eventually r⟩

-- The identity algebra rebuilds the abstract value. Its implementation
-- passes through the existing representation, with no traversal.
def identityCertificate (d : Decl) (P : Value → Prop) :
    Certificate d P (Tree d (Payload P)) where
  spec := Tree.roll
  code := .lam true (.slot 0)
  represents t v := fold (vm d P) t = v
  step := by
    intro j a k _
    have idFold : (id : Tree d (Payload P) → _) = fold Tree.roll :=
      unique Tree.roll id (fun _ _ _ => rfl)
    refine ⟨fold (vm d P) (.roll j a k),?_,?_⟩
    · exact .app .lam (.slot rfl rfl) rfl (.slot rfl rfl)
    · rw [← idFold]; rfl

end InductiveReview
