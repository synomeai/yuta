import Yuta.Ownership_AutoRegion_PremiseFold

/-! Initiality for ordered recursive premises of successful judgments.
A local choice records the pair type used at this occurrence. This is a
refinement of Fine, not an encoding of every proof of Yuta.Typing.Types.
The tree is a reference model. For a fixed selection use specialize;
splitStep also accepts an already checked subject directly. -/

namespace AutoRegion.PremiseFold.LocalRule
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing
variable {D : Fams} {i : Node} {A B : Node → Type}

/-- Only split has extra data. An occurrence carries its own evidence. -/
def Choice (D : Fams) (i : Node) : Type :=
  match i.2 with
  | .split x _ _ => {p : PairInfo // FitsSplit D i.1 x p}
  | _ => Unit

def inputs : (i : Node) → Choice D i → List Node
  | (S,.split x m t), p => nextAt (fun _ _ => p.val) S (.split x m t)
  | (S,t), _ => nextAt (fun _ _ => ⟨.index (.univ 0),.index (.univ 0)⟩) S t

inductive Derivation (D : Fams) : Node → Type where
  | node (i : Node) (v : Judgment D i) (c : Choice D i)
      (args : Each (Derivation D) (inputs i c)) : Derivation D i

structure Alg (D : Fams) (A : Node → Type) where
  step : ∀ i, Judgment D i → (c : Choice D i) → Each A (inputs i c) → A i

def tree (D : Fams) : Alg D (Derivation D) := ⟨Derivation.node⟩

mutual
def eval (a : Alg D A) : ∀ i, Derivation D i → A i
  | _, .node j v c xs => a.step j v c (each a xs)
def each (a : Alg D A) : ∀ {xs}, Each (Derivation D) xs → Each A xs
  | _, .nil => .nil
  | _, .cons d ds => .cons (eval a _ d) (each a ds)
end

def Hom (a : Alg D A) (b : Alg D B) (f : ∀ i, A i → B i) :=
  ∀ i v c xs, f i (a.step i v c xs) = b.step i v c (xs.map f)

theorem each_map (a : Alg D A) {xs} (ds : Each (Derivation D) xs) :
    each a ds = ds.map (eval a) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [each,Each.map,ih]

theorem preserves (a : Alg D A) : Hom (tree D) a (eval a) := by
  intro i v c xs
  simp only [tree,eval,each_map]

theorem initial (a : Alg D A) :
    ∃ f, Hom (tree D) a f ∧ ∀ g, Hom (tree D) a g → g = f := by
  refine ⟨eval a,preserves a,?_⟩
  intro g h
  funext i d
  induction d using Derivation.rec
      (motive_2 := fun _ ds => ds.map g = ds.map (eval a)) with
  | node j v c xs ih =>
    exact (h j v c xs).trans
      ((congrArg (a.step j v c) ih).trans (preserves a j v c xs).symm)
  | nil => rfl
  | cons d ds ih rest => rw [Each.map,Each.map,ih,rest]

def choiceAt (s : Selection D) (i : Node) (h : Judgment D i) :
    {c : Choice D i // inputs i c = nextOf s i} := by
  obtain ⟨S,t⟩ := i
  cases t
  case' app f x => cases f
  case split x m t => exact ⟨⟨s.pick S x,s.good S x m t h.2⟩,rfl⟩
  all_goals exact ⟨(),rfl⟩

def specialize (s : Selection D) (a : Alg D A) : Algebra s A where
  step i v xs :=
    let c := choiceAt s i v
    a.step i v c.val (c.property.symm ▸ xs)

theorem realizable (ok : Ready D.sig) : Nonempty (Derivation D i) ↔ Judgment D i := by
  constructor
  · rintro ⟨⟨_,v,_,_⟩⟩
    exact v
  · intro v
    obtain ⟨s⟩ := selection_exists D
    exact ⟨fold s ok (specialize s (tree D)) i v⟩

private theorem map_cast {xs ys : List Node} (f : ∀ i, A i → B i) (e : xs = ys) (as : Each A xs) :
    Each.map f (e ▸ as : Each A ys) = (e ▸ Each.map f as : Each B ys) := by cases e; rfl

/-- The previous fold is recovered without building a tree at runtime. -/
theorem fuse (ok : Ready D.sig) (s : Selection D) (a : Alg D A) (v : Judgment D i) :
    eval a i (fold s ok (specialize s (tree D)) i v) =
      fold s ok (specialize s a) i v := by
  apply fusion
  intro j h xs
  unfold specialize
  dsimp only
  rw [preserves]
  apply congrArg
  exact map_cast _ _ _

variable {S : Scope} {x m t : Expr}

/-- Pass the already computed first premise through exactly once.
The remaining two callbacks see the actual binders selected by opens. -/
def splitStep (ok : Ready D.sig) (n : Known D S)
    (v : Yuta.Admission.Fine D S (.split x m t)) (a : Alg D A)
    (first : Good D S x × A (S,x))
    (body : ∀ p : PairInfo, FitsSplit D S x p → A ((S.bind p.left).bind p.right,t))
    (motive : ∀ p : PairInfo, FitsSplit D S x p → A (S.bind (.index p.ty),m)) :
    A (S,.split x m t) :=
  let p := fromSubject ok n v first.1
  a.step _ ⟨⟨n⟩,v⟩ p (.cons first.2 (.cons (body p.val p.property)
    (.cons (motive p.val p.property) .nil)))

def proofOnly (D : Fams) : Alg D (Source D) := ⟨fun _ v _ _ => ⟨v⟩⟩

namespace Example
def plain : PairInfo := ⟨.index (.univ 1),.index (.univ 1)⟩
def expanded : PairInfo :=
  ⟨.index (.app (.lam .once .index (.univ 1) (.univ 1)) (.univ 0)),.index (.univ 1)⟩
def pair : Expr := .pack plain.ty (.univ 0) (.univ 0)
def test : Node := ({},.split pair (.univ 1) (.univ 0))

theorem fits (D : Fams) : FitsSplit D {} pair plain := by
  refine ⟨?_,⟨2,.sigma (l := 2) (r := 2) .univ .univ⟩⟩
  simp only [pair,plain,PairInfo.ty,Scope.at_,place]
  refine .pack (a := .univ 1) (e := .univ 1) (b := .index) (c := .index)
    (.sigma (l := 2) (r := 2) .univ .univ) (.refl _) (.cons ?_ (.cons ?_ .nil))
  all_goals simp [Yuta.Term.subst,mapVars]; exact .univ

theorem converts : Join expanded.ty plain.ty := by
  refine Par.join (.sigma ?_ .univ)
  simpa [Yuta.Term.subst,mapVars,expanded,plain,Binder.index] using (Par.beta (k := .once) (b := .index) (a := .univ 1) (t' := .univ 1) (x' := .univ 0) .univ .univ)

theorem fitsExpanded (D : Fams) : FitsSplit D {} pair expanded := by
  refine ⟨.conv (fits D).1 converts.symm,⟨2,.sigma (l := 2) (r := 2) ?_ .univ⟩⟩
  have app := Yuta.Typing.Derivation.app (resolve := Selected) (conversion := true) (d := D.sig) (g := []) (f := .lam .once .index (.univ 1) (.univ 1)) (x := .univ 0) (a := .univ 1) (e := .univ 2) (b := .index) (k := .once)
    (.lam .univ .univ) (.refl _) (.cons (by simp [Yuta.Term.subst,mapVars]; exact .univ) .nil)
  simpa [Yuta.Term.subst,mapVars,expanded,Binder.index] using app

theorem valid (D : Fams) : Judgment D test := by
  refine ⟨⟨Known.empty⟩,⟨.univ 1,?_⟩,false,plus (plus (times plain.left.mode.weight zero) (times plain.right.mode.weight zero)) (tail (tail zero)),?_⟩
  · change Types D.sig [] (({} : Scope).at_ (.split pair (.univ 1) (.univ 0))) _
    unfold Scope.at_
    rw [place]
    have proof := Yuta.Typing.Derivation.split (conversion := true) (e := .univ 0) (a := .univ 1) (u := .univ 1) (b := .index) (c := .index)
      (m := .univ 1) (fits D).1 (.refl _) .univ (by simp [exposePair,mapVars]; exact .univ)
    simpa [Yuta.Term.subst,mapVars,place,Scope.at_] using proof
  · refine .split (live := false) (fits D).1 (fits D).2 ?_ .useUniv .useUniv (by intro h; contradiction)
    refine .usePack (b := .index) (c := .index) (l := .univ 1) (r := .univ 1) ?_
      (.useSigma (by intro h; contradiction) (by intro h; contradiction) .useUniv .useUniv)
      .useUniv .useUniv (by intro h; contradiction) (by intro h; contradiction)
    simp only [plain,PairInfo.ty]
    exact .refl _


def observe (D : Fams) : Alg D (Choice D) := ⟨fun _ _ c _ => c⟩

theorem witnesses (ok : Ready D.sig) (p : PairInfo) (fit : FitsSplit D {} pair p) :
    Nonempty (Each (Source D) (inputs test (D := D) ⟨p,fit⟩)) := by
  have h : Yuta.Admission.Fine D {} (.split pair (.univ 1) (.univ 0)) := (valid D).2
  obtain ⟨u,_,parts⟩ := fineSplit ok Known.empty.formed h
  obtain ⟨j,ty⟩ := fit
  unfold PairInfo.ty at j ty
  obtain ⟨⟨_,w⟩,e⟩ := parts j ty
  refine ⟨.cons ⟨⟨⟨Known.empty⟩,u⟩⟩ (.cons ⟨⟨?_,e⟩⟩ (.cons ⟨⟨?_,w⟩⟩ .nil))⟩
  · exact ⟨Known.empty.bindPair ok ty⟩
  · exact ⟨Known.empty.bind ok (.index _) ty⟩

/-- Both presentations type the very same closed split. No map out of
the proof-irrelevant judgment can recover which one the rule used. -/
theorem noHom (ok : Ready D.sig) :
    ¬ ∃ f, Hom (proofOnly D) (observe D) f := by
  rintro ⟨f,h⟩
  obtain ⟨as⟩ := witnesses ok plain (fits D)
  obtain ⟨bs⟩ := witnesses ok expanded (fitsExpanded D)
  have l := h test (valid D) ⟨plain,fits D⟩ as
  have r := h test (valid D) ⟨expanded,fitsExpanded D⟩ bs
  have impossible : plain = expanded :=
    congrArg (fun c : {p // FitsSplit D {} pair p} => c.val) (l.symm.trans r)
  have neq := congrArg (fun p => p.left.ty) impossible
  change Expr.univ 1 = Expr.app _ _ at neq
  contradiction
end Example


/-- Ordered addresses depend only on the outer syntax, even if split
choices differ at equal occurrences. -/
theorem shape (i : Node) (c : Choice D i) :
    (inputs i c).map Prod.snd = children i.2 := by
  obtain ⟨S,t⟩ := i
  cases t
  case' app f x => cases f
  all_goals simp [inputs,nextAt,children,List.map_map,Function.comp_def]

def present (t : Expr) : Path → Bool
  | [] => true
  | k::p => match (children t)[k]? with
    | none => false
    | some x => present x p

def audit (a : Alg D A) : Alg D (Traced A) where
  step j v c xs := (a.step j v c (xs.map fun _ u => u.1), [] :: paths xs 0)

theorem unchanged (a : Alg D A) (d : Derivation D i) :
    (eval (audit a) i d).1 = eval a i d := by
  induction d using Derivation.rec
    (motive_2 := fun _ xs => (each (audit a) xs).map (fun _ u => u.1) = each a xs) with
  | node j v c xs ih =>
    rw [eval,eval]
    exact congrArg (a.step j v c) ih
  | nil => rfl
  | cons d ds ih rest => rw [each,Each.map,each,ih,rest]

theorem exactlyOnce (a : Alg D A) (d : Derivation D i) :
    ∀ p, (eval (audit a) i d).2.count p = if present i.2 p then 1 else 0 := by
  induction d using Derivation.rec
    (motive_2 := fun xs ds => ∀ k j p,
      (paths (each (audit a) ds) k).count ((k+j)::p) =
      if (match (xs.map Prod.snd)[j]? with
          | none => false
          | some x => present x p) then 1 else 0) with
  | node j v c xs ih =>
    intro p
    rw [eval]
    cases p with
    | nil => simp [audit,noEmpty,present]
    | cons k p =>
      have h := ih 0 k p
      rw [Nat.zero_add,shape] at h
      cases e : (children j.2)[k]? <;> simpa [audit,present,e] using h
  | nil => simp [each,paths]
  | cons d ds ih rest =>
    rename_i k j p
    cases j with
    | zero => simp [each,paths,prefixCount,before _ k (k+1) p (by omega),ih]
    | succ j =>
      simp only [each,paths,List.count_append,prefixCount,List.map_cons,List.getElem?_cons_succ]
      rw [ite_eq_right (by omega),Nat.zero_add,show k+j.succ = k+1+j by omega]
      exact rest _ _ _


/-- The split rule commutes with interpreting the tree, including both
changed scopes. The direct version needs only the child outputs. -/
theorem splitFusion (ok : Ready D.sig) (n : Known D S)
    (v : Yuta.Admission.Fine D S (.split x m t)) (a : Alg D A)
    (first : Good D S x × Derivation D (S,x))
    (body : ∀ p : PairInfo, FitsSplit D S x p → Derivation D ((S.bind p.left).bind p.right,t))
    (motive : ∀ p : PairInfo, FitsSplit D S x p → Derivation D (S.bind (.index p.ty),m)) :
    eval a _ (splitStep ok n v (tree D) first body motive) =
      splitStep ok n v a (first.1,eval a _ first.2)
        (fun p h => eval a _ (body p h)) (fun p h => eval a _ (motive p h)) := by
  unfold splitStep
  simp only [tree,eval,each]

namespace Example
private def probe : Bool :=
  let k : Surface.Kernel := default
  let ok := k.log.tabled.table.2.ready
  match walk ok Known.empty pair with
  | .no _ => false
  | .yes g =>
    let result := splitStep (x := pair) (m := .univ 1) (t := .univ 0)
      ok Known.empty (valid k.fams).2 (observe k.fams)
      (g,()) (fun _ _ => ()) (fun _ _ => ())
    result.val.ty == plain.ty

#guard probe
end Example

private theorem map_map {C : Node → Type} {ys} (xs : Each A ys)
    (f : ∀ j, A j → B j) (g : ∀ j, B j → C j) :
    (xs.map f).map g = xs.map (fun j x => g j (f j x)) := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [Each.map,ih]

/-- Exact boundary for discarding choices. A judgment-only interpreter
exists precisely when all derivations at each index agree on its output. -/
theorem descends_iff (ok : Ready D.sig) (a : Alg D A) :
    (∃ f, Hom (proofOnly D) a f) ↔
      ∀ j (d e : Derivation D j), eval a j d = eval a j e := by
  let forget : ∀ j, Derivation D j → Source D j :=
    fun _ d => match d with | .node _ v _ _ => ⟨v⟩
  constructor
  · rintro ⟨f,h⟩ j d e
    have comp : Hom (tree D) a (fun k t => f k (forget k t)) := by
      intro k v c xs
      refine (h k v c (xs.map forget)).trans ?_
      rw [map_map]
    obtain ⟨_,_,uniq⟩ := initial a
    have eq := (uniq _ (preserves a)).trans (uniq _ comp).symm
    rw [eq]
    exact congrArg (f j) (Subsingleton.elim _ _)
  · intro agree
    let choose : ∀ j, Source D j → Derivation D j :=
      fun _ v => Classical.choice ((realizable ok).mpr v.down)
    refine ⟨fun j v => eval a j (choose j v),?_⟩
    intro j v c xs
    refine (agree j _ (.node j v c (xs.map choose))).trans ?_
    rw [eval,each_map]
    rw [map_map]

#print axioms descends_iff
#print axioms initial
#print axioms realizable
#print axioms fuse
#print axioms Example.noHom
#print axioms unchanged
#print axioms exactlyOnce
#print axioms splitFusion
end AutoRegion.PremiseFold.LocalRule
