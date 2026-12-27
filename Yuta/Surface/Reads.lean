import Yuta.Surface.CallPath

/-! Statements of the simultaneous induction for the second reading. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig)
open OneContext.Moves (El Vals)

variable {s : Sig} {L : String → Prop}

abbrev Wants (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (want : Option Expr) : Prop := ∀ g, want = some g → IsTy s Q L g
theorem Wants.none {Q} : Wants s Q L none := fun _ e => by cases e
theorem IsTy.want {Q g} (h : IsTy s Q L g) : Wants s Q L (some g) := fun _ e => by cases e; exact h
theorem Wants.on {Q Q' L'} {want} (h : Wants s Q L want) (g : Stays L Q L' Q') : Wants s Q' L' want := fun a e => (h a e).on g
theorem Vars.on {Q Q' L'} {vars} (h : Vars s Q L vars) (g : Stays L Q L' Q') : Vars s Q' L' vars := fun x i => (h x i).on g

/-- What a pattern gives. -/
abbrev VarsIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R (Option (List (String × Expr × Expr)))) : Prop :=
  Says s P L v c x (fun L r => ∀ vars, r = some vars → ∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    fun θ r => ∀ vars, r = some vars → ∀ x ∈ vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)

/-- All the variables and the two sides of an equation are inputs too.
    A global entry can only be used at a type realized by the interpretation.
    This includes module inputs, not just external entries. -/
structure Started (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    : Prop extends CheckedState L v c where
  globals : ∀ θ, Now s P L v c θ → ∀ e ∈ c.env.globals, L e.name →
    El s.fams (θ.glob e.name) (θ.act e.binding.ty)
  localsAt : ∀ u ∈ v.vars, Domains s P L v c u.2.1
  capturedAt : ∀ f ∈ c.waiting, ∀ u ∈ f.view.vars, Domains s P L v c u.2.1
  factsAt : ∀ p ∈ c.facts, Domains s P L v c p.1 ∧ Domains s P L v c p.2

/-- A value supplied to a reader carries both its derivation and the
    interpretation of the arguments that the reader can inspect. -/
structure Subject (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (t a : Expr) : Prop extends Checked s (Now s P L v c) L c t a where
  domains : Domains s P L v c t

/-- The remaining clauses whose recursive calls must carry the new state. -/
structure ReaderCore (s : Sig) (n : Nat)
    (start : (SigMap → Prop) → (String → Prop) → View → Case → Prop)
    (values : (SigMap → Prop) → (String → Prop) → View → Case → List Expr → Prop) : Prop where
  written : ∀ {P L v c} e, start P L v c → TypeIs s P L v c (written n e)
  family_ : ∀ {P L v c} p r xs, start P L v c → TypeIs s P L v c (family_ n p r xs)
  indices : ∀ {P L v c} p as xs done, start P L v c → values P L v c done → IsTele s (Now s P L v c) L done.reverse (as.map Binder.index) →
    Says s P L v c (indices n p as xs done) (fun L r => Ins L 0 r)
      fun θ r => ∃ more : List Expr, r = done ++ more ∧ Vals s.fams (done.reverse.map θ.act) ((as.map Binder.index).map θ.binder) (more.map θ.act)
  params : ∀ {P L v c} ps law once out seen, start P L v c → (∀ {P L v c} seen, start P L v c → TypeIs s P L v c (out seen)) →
    TypeIs s P L v c (params n ps law once out seen)
  term : ∀ {P L v c} e want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (term n e want)
  build : ∀ {P L v c} p k xs want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (build n p k xs want)
  fields : ∀ {P L v c} k fs xs seen, start P L v c → values P L v c seen → fs.length = xs.length → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    Says s P L v c (fields n k fs xs seen) (fun L r => Ins L 0 r ∧ r.length = seen.length+fs.length)
      fun θ r => ∃ more : List Expr, r = more.reverse ++ seen ∧ Vals s.fams (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act)
  function : ∀ {P L v c} p x ts xs want, start P L v c → Wants s (Now s P L v c) L want → TermIs s P L v c (function n p x ts xs want)

/-- The variants share their conclusions. Unrestricted and DerivedReads
    are used to state the counterexamples to earlier induction hypotheses. -/
structure Readers (s : Sig) (n : Nat)
    (start : (SigMap → Prop) → (String → Prop) → View → Case → Prop)
    (input : (SigMap → Prop) → (String → Prop) → View → Case → Expr → Expr → Prop)
    (values : (SigMap → Prop) → (String → Prop) → View → Case → List Expr → Prop)
    (pattern : (SigMap → Prop) → (String → Prop) → View → Case → Pat → Expr → Expr → Prop)
    (parts : (SigMap → Prop) → (String → Prop) → View → Case → List Pat → List Expr → List Expr → Prop) : Prop extends ReaderCore s n start values where
  type : ∀ {P L v c} e, start P L v c → TypeIs s P L v c (type n e)
  check : ∀ {P L v c} e a, start P L v c → IsTy s (Now s P L v c) L a → ValueIs s P L v c a (check n e a)
  lambda : ∀ {P L v c} p ps body g, start P L v c → IsTy s (Now s P L v c) L g → AsIs s P L v c g (lambda n p ps body g)
  apply : ∀ {P L v c} p f a xs, start P L v c → input P L v c f a → TermIs s P L v c (apply n p f a xs)
  buildIn : ∀ {P L v c} p k xs inst, start P L v c → inst ∈ v.w.insts → TermIs s P L v c (buildIn n p k xs inst)
  arms : ∀ {P L v c} p same x a split want arms, start P L v c → (∀ u ∈ same, input P L v c u.2.1 u.2.2) → input P L v c x a → Wants s (Now s P L v c) L want →
    TermIs s P L v c (armsOf n p same x a split want arms)
  bindPat : ∀ {P L v c} q x a, start P L v c → pattern P L v c q x a → VarsIs s P L v c (bindPat n q x a)
  bindAll : ∀ {P L v c} k qs xs fs seen, start P L v c → parts P L v c qs xs seen → IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    AreVals s (Now s P L v c) L seen (fs.map (Field.binding k)) xs → VarsIs s P L v c (bindAll n k qs xs fs seen)

abbrev Unrestricted (s : Sig) (n : Nat) := Readers s n
  (fun _ => Made) (fun P L v c => Is s (Now s P L v c) L) (fun _ _ _ _ _ => True)
  (fun P L v c _ => Is s (Now s P L v c) L) (fun _ _ _ _ _ _ _ => True)

abbrev DerivedReads (s : Sig) (n : Nat) := Readers s n (Started s) (Subject s)
  (fun P L v c xs => ∀ x ∈ xs, ∃ a, Subject s P L v c x a)
  (fun P L v c _ => Subject s P L v c)
  (fun P L v c _ xs seen => ∀ x ∈ xs ++ seen, ∃ a, Subject s P L v c x a)

theorem DerivedReads.zero : DerivedReads s 0 := by
  constructor <;> first | (constructor <;> intros <;> exact .deep) | (intros; first | (unfold Reread.armsOf; exact .deep) | exact .deep)

/-- A continuation is needed only for an actual successful prefix. -/
def Following {α} (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    (run : R α) (r : α) (Q : SigMap → Prop) (M : String → Prop) (d : Case) :=
  run v c = .ok (r,d) ∧ Made M v d ∧ Stays L (Now s P L v c) M (Now s Q M v d)

/- At each pattern that decomposes a value, check the calls needed to
    expose it. Components are inspected only after their parent is exposed. -/
mutual
def PatPath (s : Sig) (v : View) :
    Nat → (SigMap → Prop) → (String → Prop) → Case → Pat → Expr → Prop
  | 0,_,_,_,_,_ => True
  | n+1,P,L,c,.tuple _ l r,x =>
    CheckedPath s v n P L c x ∧
    ∀ S y z Q M d, Following s P L v c (reached n x) (.pack S y z) Q M d →
      PatPath s v n Q M d l y ∧
      ∀ a vars R K e, Following s Q M v d (bindPat n l y a) (some vars) R K e →
        PatPath s v n R K e r z
  | n+1,P,L,c,.ctor _ _ qs,x =>
    CheckedPath s v n P L c x ∧
    ∀ k i ys Q M d, Following s P L v c (reached n x) (.intro k i ys) Q M d →
      AllPaths s v n Q M d qs ys
  | _+1,_,_,_,_,_ => True
def AllPaths (s : Sig) (v : View) :
    Nat → (SigMap → Prop) → (String → Prop) → Case → List Pat → List Expr → Prop
  | 0,_,_,_,_,_ => True
  | n+1,P,L,c,q::qs,x::xs =>
    PatPath s v n P L c q x ∧
    ∀ a vars Q M d, Following s P L v c (bindPat n q x a) (some vars) Q M d →
      AllPaths s v n Q M d qs xs
  | _+1,_,_,_,_,_ => True
end

/-- In addition to a derivation, retain evidence at the first application
    inspected by the reader. Later applications are checked by PatPath. -/
structure ReadyValue (s : Sig) (P : SigMap → Prop) (L : String → Prop)
    (v : View) (c : Case) (t a : Expr) : Prop where
  typed : InCase s P L v c t a
  domains : Domains s P L v c t

/-- A table entry denotes its saved body on admissible arguments. The
    quantification is over actual entries, not over arbitrary tables. -/
def RealizesTable (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) :=
  ∀ f ∈ c.waiting, ∀ i x k b a t, settle f.type v c = .ok (.pi k b a t,c) →
    ReadyValue s P L v c x a → CheckedPath s v i P L c x →
    Says s P L v c (called i f x) (fun M u => In M 0 u)
      (fun η u => Agree η (.app (.global f.name) x) u)

structure Ready (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case)
    : Prop extends Made L v c where
  unique : UniqueNames c.env.globals
  globals : ∀ θ, Now s P L v c θ → ∀ e ∈ c.env.globals, L e.name →
    El s.fams (θ.glob e.name) (θ.act e.binding.ty)
  locals : ∀ u ∈ v.vars, ReadyValue s P L v c u.2.1 u.2.2
  captures : ∀ f ∈ c.waiting, ∀ u ∈ f.view.vars, ReadyValue s P L v c u.2.1 u.2.2
  factsTyped : ∀ p ∈ c.facts, ∃ a, ReadyValue s P L v c p.1 a ∧ ReadyValue s P L v c p.2 a
  table : RealizesTable s P L v c

abbrev Reads (s : Sig) (n : Nat) := Readers s n (Ready s) (ReadyValue s)
  (fun P L v c xs => ∀ x ∈ xs, ∃ a, ReadyValue s P L v c x a)
  (fun P L v c q x a => ReadyValue s P L v c x a ∧ PatPath s v n P L c q x)
  (fun P L v c qs xs seen =>
    (∀ x ∈ xs ++ seen, ∃ a, ReadyValue s P L v c x a) ∧ AllPaths s v n P L c qs xs)

theorem Reads.zero : Reads s 0 := by
  constructor <;> first | (constructor <;> intros <;> exact .deep) | (intros; first | (unfold Reread.armsOf; exact .deep) | exact .deep)

#print axioms Reads.zero
end Surface.Reread
