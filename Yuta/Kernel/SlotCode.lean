import Yuta.Surface.NativePlan
import Yuta.Kernel.PlacementPreservation
import Yuta.Kernel.Decide
import Yuta.Kernel.ComputeSoundness

namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Admission
open Yuta.Typing (Each)

theorem findFamily {d : Yuta.Typing.Sig} {k f} (h : d.find k = some f) : family (families d) k = .ok f.shape := by
  have e : (families d).families.lookup k = some (f.share.isSome,f.shape) := by
    unfold families Yuta.Typing.Sig.find Yuta.Typing.Table.find at *
    generalize d.fams = l at h
    induction l with
    | nil => simp at h
    | cons g l ih =>
      simp only [List.find?_cons] at h
      simp only [List.map_cons,List.lookup_cons]
      by_cases e : g.name = k
      · simp [e] at h; subst h; simp [e]
      · rw [show (g.name == k) = false by simpa using e] at h
        rw [show (k == g.name) = false by simpa using Ne.symm e]; exact ih h
  simp only [family,e]; rfl

/-- A visible beta step also omits an unused live operand. Inspect
the body only for live binders, never for logical evidence. -/
@[inline] def betaDemand (b : YutaUsage.Mode) (e : Expr) :=
  b.live && (free e).headD false

/- Relate each source rule directly to its chosen implementation.
The result can be an executable function. No intermediate syntax is required. -/
mutual
inductive Generates {α : Type} (o : Native.Ops α) (d : Yuta.Typing.Sig) : Scope → List Bool → Expr → α → Prop where
  | slot : Generates o d s l (.var i) (if l[i]? == some true then o.var i else o.empty)
  | univ : Generates o d s l (.univ u) o.empty
  | pi : Generates o d s l (.pi k b a t) o.empty
  | sigma : Generates o d s l (.sigma b c a t) o.empty
  | fam : Generates o d s l (.fam k xs) o.empty
  | lam : Generates o d (s.bind ⟨b,s.at_ a⟩) (b.live::l) e c → Generates o d s l (.lam k b a e) (o.fn c)
  | redex : Generates o d (s.put b (s.at_ x)) (b.live::l) e c → Generates o d s l x y →
      Generates o d s l (.app (.lam k b a e) x) (o.beta c (if betaDemand b e then y else o.empty))
  | app : IsLambda f = false → Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B) →
      Generates o d s l f u → Generates o d s l x v →
      Generates o d s l (.app f x) (o.call u (if b.live then v else o.empty))
  | pack : Join (s.at_ a) (.sigma b c A B) → Generates o d s l x u → Generates o d s l y v →
      Generates o d s l (.pack a x y) (o.pair b.live c.live (if b.live then u else o.empty) (if c.live then v else o.empty))
  | unpack : Yuta.Typing.Types d s.ctx (s.at_ x) (.sigma b c A B) →
      Generates o d s l x u → Generates o d ((s.bind ⟨b,A⟩).bind ⟨c,B⟩) (true::true::l) e v →
      Generates o d s l (.split x m e) (o.split u v)
  | node : d.find k = some f → f.shape.rows[i]? = some row → GeneratesFields o d s l k row.fields xs cs →
      Generates o d s l (.intro k i xs) (o.node k i cs)
  | elim : List.length cs = List.length bs →
      (∀ (i : Nat) b c, bs[i]? = some b → cs[i]? = some c → Generates o d s l b c) →
      Generates o d s l x u → Generates o d s l (.elim k p m bs x) (o.elim p cs u)
inductive GeneratesFields {α : Type} (o : Native.Ops α) (d : Yuta.Typing.Sig) : Scope → List Bool → String →
    List Field → List Expr → List α → Prop where
  | nil : GeneratesFields o d s l k fs [] []
  | empty : GeneratesFields o d s l k [] xs []
  | cons : Generates o d s l x c → GeneratesFields o d s l k fs xs cs →
      GeneratesFields o d s l k (f::fs) (x::xs) ((if (f.binding k).mode.live then c else o.empty)::cs)
end

abbrev Emits := Generates Native.instructions
abbrev EmitFields := GeneratesFields Native.instructions

/-- Projection of the outer form after substituting visible arguments.
The slots of the enclosing runtime environment stay abstract, even when
a module happens to know their definitions. -/
inductive Root where
  | fresh
  | slot (i : Nat)
  | unknown
  deriving DecidableEq, Repr

def Root.head : Expr → Root
  | .var i => .slot i
  | .lam .. | .pack .. | .intro .. => .fresh
  | _ => .unknown

-- Specification only. Emission computes this from the already available
-- children, without building a substituted term or traversing code.
def Root.of (t : Expr) := head (place .var t)

def Root.put (arg : Root) : Root → Root
  | .slot 0 => arg
  | .slot (i+1) => .slot i
  | r => r

theorem Root.beta {k b a e x} :
    Root.of (.app (.lam k b a e) x) = (Root.of x).put (Root.of e) := by
  have sub (s : Sub) : place s e = Yuta.Metatheory.run s (place .var e) := by
    rw [runPlace,show Yuta.Metatheory.run s ∘ Expr.var = s from funext fun _ => runVar ..]
  unfold Root.of
  rw [place,sub (Yuta.Metatheory.Sub.put _ _)]
  cases place .var e with
  | var i => cases i <;> rw [runVar] <;> rfl
  | _ => simp only [runGlobal,runUniv,runPi,runLam,runApp,runSigma,runPack,
      runSplit,runFam,runIntro,runElim] <;> rfl

theorem Root.opaque {f x} (no : IsLambda f = false) : Root.of (.app f x) = .unknown := by
  unfold Root.of
  rw [place.eq_8 _ _ _ (by rintro k b a t rfl; contradiction)]
  rfl

/-- One field argument, and one induction hypothesis for each recursive
field. The argument of the eliminated value carries no independent grant. -/
def Root.arity : List Bool → Nat
  | [] => 0
  | b::bs => (if b then arity bs + 1 else arity bs) + 1

-- Specification only. Each binder discharges one entry of the substitution.
def Root.after : Nat → Expr → Root
  | 0,t => Root.of t
  | k+1,.lam _ _ _ e => Root.unknown.put (after k e)
  | _+1,_ => .unknown

/-- Exit summaries are relative to the environment under the leading
binders. A closure retains its body's table at compile time only. -/
def Root.exits : Expr → List Root
  | .lam _ _ _ e => exits e
  | .elim _ rs _ bs _ => List.zipWith (fun bits t => after (arity bits) t) rs bs
  | _ => []

/-- Proof-only substitution schedule. A field never carries an independent
grant. A recursive argument can inherit exactly what dispatch proves. -/
def parameters (grant : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => false :: (if b then grant :: parameters grant bs else parameters grant bs)

def argRoot (b : Bool) : Root := if b then .fresh else .unknown

def afterArgs : List Bool → Expr → Root
  | [],t => Root.of t
  | b::bs,.lam _ _ _ e => (argRoot b).put (afterArgs bs e)
  | _::_,_ => .unknown

def FreshArms (rs : List (List Bool)) (bs : List Expr) : Prop :=
  ∀ (i : Nat) bits arm, rs[i]? = some bits → bs[i]? = some arm →
    afterArgs (parameters true bits) arm = .fresh

def FreshElim : Expr → Prop
  | .elim _ rs _ bs _ => FreshArms rs bs
  | _ => False

/-- The root before substituting the fields of a method. -/
def Root.under : Nat → Expr → Root
  | 0,t => Root.of t
  | k+1,.lam _ _ _ e => Root.under k e
  | _+1,_ => .unknown

/-- A method either has its own exit or forwards a particular recursive
argument. Indices count fields, not curried binders. -/
inductive Relay where
  | exit (r : Root)
  | child (i : Nat)
  deriving Repr, DecidableEq

def Relay.add (b : Bool) : Relay → Relay
  | .child i => .child (i+1)
  | .exit x =>
    if b then if x = .slot 0 then .child 0 else .exit (.put .unknown (.put .unknown x))
    else .exit (.put .unknown x)

def Relay.of (bits : List Bool) (t : Expr) :=
  bits.foldr Relay.add (.exit (Root.under (Root.arity bits) t))

def Relay.table : Expr → List Relay
  | .elim _ rs _ bs _ => List.zipWith Relay.of rs bs
  | _ => []

namespace Direct
variable {d : Yuta.Typing.Sig} {s : Scope} {t : Expr}

-- A curried method is fresh while partially applied. At full arity the
-- captured root is known. Additional applications have no such guarantee.
def result (head : Nat × Root) (n : Nat) :=
  if n < head.1 then Root.fresh else if n = head.1 then head.2 else .unknown

private def bindArg (head : Nat × Root) : Nat × Root :=
  (head.1 + 1,Root.unknown.put head.2)

private theorem resultSucc (head : Nat × Root) (n : Nat) :
    result (bindArg head) (n + 1) = Root.unknown.put (result head n) := by
  simp only [result,bindArg,Nat.succ_lt_succ_iff,Nat.succ.injEq]
  split <;> first | rfl | split <;> rfl

theorem fold_under (k : List Bool) (t : Expr) :
    k.foldr (fun flag => (argRoot flag).put) (Root.under k.length t) = afterArgs k t := by
  induction k generalizing t with
  | nil => rfl
  | cons b k ih =>
    have unk : k.foldr (fun flag => (argRoot flag).put) Root.unknown = .unknown := by
      clear ih
      induction k with
      | nil => rfl
      | cons b k ih => rw [List.foldr_cons,ih]; rfl
    cases t <;> simp only [List.length_cons,List.foldr_cons,Root.under,afterArgs,unk,ih] <;> rfl

def relayRoot : Relay → Root
  | .exit r => r
  | .child _ => .fresh

private def supply (r : Root) : List Bool → Nat × Relay
  | [] => (0,.exit r)
  | b::bs =>
    let (n,x) := supply r bs
    ((if b then n+1 else n)+1,x.add b)

private theorem supply_eq (r : Root) (bits : List Bool) :
    supply r bits = (Root.arity bits,bits.foldr Relay.add (.exit r)) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [supply,Root.arity,ih]

theorem parameters_length (grant : Bool) (bits : List Bool) :
    (parameters grant bits).length = Root.arity bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [parameters,Root.arity,ih]

private theorem relay_eq (r : Root) (bits : List Bool) :
    relayRoot (bits.foldr Relay.add (.exit r)) =
      (parameters true bits).foldr (fun b => (argRoot b).put) r := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [List.foldr_cons,parameters,Bool.false_eq_true,ite_false,ite_true,← ih]
    all_goals
      cases bs.foldr Relay.add (.exit r) with
      | child => rfl
      | exit x =>
        cases x with
        | slot i => cases i <;> rfl
        | _ => rfl

private theorem relay_fixed (bits : List Bool) (r : Root) (h : r = .fresh ∨ r = .unknown) :
    bits.foldr Relay.add (.exit r) = .exit r := by
  induction bits with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons,ih]; rcases h with rfl|rfl <;> cases b <;> rfl

/-- Interpret each operation in an arbitrary placement. Entering a binder
protects its local slot from the renaming of the outer environment. -/
private abbrev Builder := Ren → Native.Emit

@[inline] private def builders : Native.Ops Builder where
  empty := fun _ {_} o => o.empty
  var i := fun r {_} o => o.var (r.to i)
  fn b := fun r {_} o => o.fn (b r.up o)
  beta b a := fun r {_} o => o.beta (b r.up o) (a r o)
  call f a := fun r {_} o => o.call (f r o) (a r o)
  pair l k a b := fun r {_} o => o.pair l k (a r o) (b r o)
  split a b := fun r {_} o => o.split (a r o) (b r.up.up o)
  node k i xs := fun r {_} o => o.node k i (xs.map fun x => x r o)
  elim p bs x := fun r {_} o => o.elim p (bs.map fun b => b r o) (x r o)

private theorem project {l f} (h : Generates builders d s l t f)
    {z : Native.Target} (o : Native.Ops z.Out) : Generates o d s l t (f .same o) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ =>
      GeneratesFields o d s l k fs xs (cs.map fun (x : Builder) => x .same o)) with
  | slot => rw [apply_ite (fun x : Builder => x .same o)]; exact .slot
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam
  | lam _ b => simp only [builders,Ren.up_same]; exact .lam b
  | redex _ _ b x =>
    simp only [builders,Ren.up_same]
    rw [apply_ite (fun x : Builder => x .same o)]; exact .redex b x
  | app no j _ _ f x =>
    simp only [builders,apply_ite (fun x : Builder => x .same o)]
    exact .app no j f x
  | pack j _ _ x y =>
    simp only [builders]
    simp only [apply_ite (fun x : Builder => x .same o)]; exact .pack j x y
  | unpack j _ _ x b => simp only [builders,Ren.up_same]; exact .unpack j x b
  | node found tag _ xs => exact .node found tag xs
  | elim len _ _ bs x =>
    refine .elim (by rw [List.length_map,len]) ?_ x
    intro i b c hb hc
    rw [List.getElem?_map] at hc
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact bs i _ _ hb e
  | nil => exact .nil
  | empty => exact .empty
  | cons _ _ x xs =>
    simp only [List.map_cons]
    rw [apply_ite (fun x : Builder => x .same o)]; exact .cons x xs

end Direct

-- Proofs of conversion can differ. Sigma injectivity fixes both erasure bits.
open Yuta.Typing in
private theorem retypeTerm {g t a} (j : Types d g t a) :
    ∀ {h}, Retypes g h → Types d h t a := by
  induction j using Types.induct
    (motive_2 := fun g seen bs xs _ => ∀ {h}, Retypes g h → Insts d h seen bs xs)
    (motive_3 := fun g n ps k xs m cs _ => ∀ {h}, Retypes g h → Arms d h n ps k xs m cs) <;>
    (first | intro h w | rename_i h w)
  case var e =>
    obtain ⟨_,f,_,p⟩ := w _ _ e
    exact .conv (.var f) p
  case pi a e => exact .pi (a w) (e (w.cons (.refl _)))
  case sigma a e => exact .sigma (a w) (e (w.cons (.refl _)))
  case lam a e => exact .lam (a w) (e (w.cons (.refl _)))
  case split j _ _ x m t =>
    exact .split (x w) j (m (w.cons (.refl _))) (t ((w.cons (.refl _)).cons (.refl _)))
  case app j _ f x => exact .app (f w) j (x w)
  case pack j _ a xs => exact .pack (a w) j (xs w)
  case fam f _ xs => exact .fam f (xs w)
  case intro f r _ xs => exact .intro f r (xs w)
  case elim f l b _ j n i _ _ x m arms => exact .elim f l b (x w) j n i (m w) (arms w)
  case conv j x => exact .conv (x w) j
  case cons x xs => exact .cons (x w) (xs w)
  case branch e i _ _ x xs => exact .branch e i (x w) (xs w)
  all_goals constructor! <;> assumption

theorem Generates.retype {α} {o : Native.Ops α} {l t c} (h : Generates o d s l t c) :
    ∀ {g}, Yuta.Typing.Retypes s.ctx g → Generates o d {s with ctx := g} l t c := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => ∀ {g}, Yuta.Typing.Retypes s.ctx g →
      GeneratesFields o d {s with ctx := g} l k fs xs cs) <;> (first | intro g w | rename_i g w)
  case lam ih => exact .lam (ih (w.cons (.refl _)))
  case redex b x => exact .redex (b w) (x w)
  case app no j _ _ f x => exact .app no (retypeTerm j w) (f w) (x w)
  case pack j _ _ x y => exact .pack j (x w) (y w)
  case unpack j _ _ x b => exact .unpack (retypeTerm j w) (x w) (b ((w.cons (.refl _)).cons (.refl _)))
  case node p q _ xs => exact .node p q (xs w)
  case elim e _ _ bs x => exact .elim e (fun i b c p q => bs i b c p q w) (x w)
  case cons x xs => exact .cons (x w) (xs w)
  all_goals constructor

theorem Generates.unique {α} {o : Native.Ops α} {c : α} (h : Generates o d s l t c) : ∀ {c'}, Generates o d s l t c' → c = c' := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => ∀ {cs'}, GeneratesFields o d s l k fs xs cs' → cs = cs') <;>
    (first | intro out other | rename_i out other) <;> cases other <;> try rfl
  case lam.lam ih _ other => rw [ih other]
  case redex.redex b x _ _ y e => rw [b e,x y]
  case redex.app => contradiction
  case app.redex => contradiction
  case app.app j _ _ f x _ _ _ _ _ _ _ k g y =>
    cases (Yuta.Typing.typeUnique j k).pi.2.1
    rw [f g,x y]
  case pack.pack j _ _ x y _ _ _ _ _ _ k a b =>
    obtain ⟨rfl,rfl,_⟩ := (j.symm.trans k).sigma
    rw [x a,y b]
  case unpack.unpack j _ _ x e _ _ _ _ _ _ k y f =>
    obtain ⟨rfl,rfl,p,q⟩ := (Yuta.Typing.typeUnique j k).sigma
    rw [x y,e (f.retype ((Yuta.Typing.Retypes.refl.cons p.symm).cons q.symm))]
  case node.node p q _ ih _ _ _ p' q' w =>
    cases Option.some.inj (p.symm.trans p')
    cases Option.some.inj (q.symm.trans q')
    rw [ih w]
  case elim.elim len _ _ arms x _ _ len' arms' y =>
    rw [x y]
    congr 1
    apply List.ext_getElem (len.trans len'.symm)
    intro i h k
    exact arms i _ _ (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem h) (arms' i _ _ (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem k))
  case cons.cons x xs _ _ y ys => rw [x y,xs ys]

namespace Direct
variable {d : Yuta.Typing.Sig} {s : Scope} {t : Expr}

private theorem notFn {f l c} (no : IsLambda f = false) (h : Emits d s l f c) :
    ∀ r b, c.rename r ≠ .fn b := by
  cases h <;> intro r b e <;> simp [Native.instructions,Code.rename] at e
  split at e <;> simp [Code.rename] at e
  contradiction

private noncomputable def interpret (c : Code) : Builder :=
  fun r {_} o => Native.model o (c.rename r)

private theorem interpret_ite (p : Prop) [Decidable p] (x : Code) :
    interpret (if p then x else .absent) = if p then interpret x else builders.empty := by
  split; · rfl
  funext r z o; simp only [interpret,Code.rename,Native.model,builders]

private theorem interpret_emits {l c} (h : Emits d s l t c) :
    Generates builders d s l t (interpret c) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => GeneratesFields builders d s l k fs xs (cs.map interpret)) with
  | slot =>
    dsimp only [Native.instructions]
    rw [interpret_ite]
    have e (i : Nat) : interpret (.slot i) = builders.var i := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    rw [e]; exact .slot
  | univ | pi | sigma | fam =>
    have e : interpret .absent = builders.empty := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    dsimp only [Native.instructions]; rw [e]; constructor
  | lam _ b =>
    have eq (c : Code) : interpret (.fn c) = builders.fn (interpret c) := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    dsimp only [Native.instructions]; rw [eq]; exact .lam b
  | redex _ _ b x =>
    have eq (c v : Code) : interpret (.call (.fn c) v) = builders.beta (interpret c) (interpret v) := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    dsimp only [Native.instructions]; rw [eq,interpret_ite]; exact .redex b x
  | app no j a _ f x =>
    have eq (u v : Code) (h : ∀ r b, u.rename r ≠ .fn b) :
        interpret (.call u v) = builders.call (interpret u) (interpret v) := by
      funext r z o
      simp only [interpret,Code.rename,Native.model.eq_5 o _ _ (h r),builders]
    dsimp only [Native.instructions]; rw [eq _ _ (notFn no a),interpret_ite]
    exact .app no j f x
  | pack j _ _ x y =>
    have eq (l k c v) : interpret (.pair l k c v) = builders.pair l k (interpret c) (interpret v) := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    dsimp only [Native.instructions]; rw [eq,interpret_ite,interpret_ite]; exact .pack j x y
  | unpack j _ _ x b =>
    have eq (c v) : interpret (.split c v) = builders.split (interpret c) (interpret v) := by
      funext r z o; simp only [interpret,Code.rename,Native.model,builders]
    dsimp only [Native.instructions]; rw [eq]; exact .unpack j x b
  | node found tag _ xs =>
    have eq (k i cs) : interpret (.node k i cs) = builders.node k i (cs.map interpret) := by
      funext r z o
      simp only [interpret,Code.rename,Native.model,builders,List.map_map,Function.comp_def]
    dsimp only [Native.instructions]; rw [eq]
    exact .node found tag xs
  | elim len _ _ bs x =>
    have eq (p cs c) : interpret (.elim p cs c) = builders.elim p (cs.map interpret) (interpret c) := by
      funext r z o
      simp only [interpret,Code.rename,Native.model,builders,List.map_map,Function.comp_def]
    dsimp only [Native.instructions]; rw [eq]
    refine .elim (by rw [List.length_map,len]) ?_ x
    intro i b c hb hc
    rw [List.getElem?_map] at hc
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact bs i _ _ hb e
  | nil => exact .nil
  | empty => exact .empty
  | cons _ _ x xs =>
    dsimp only [Native.instructions]; rw [List.map_cons,interpret_ite]
    exact .cons x xs


structure Output (d : Yuta.Typing.Sig) (s : Scope) (t : Expr) where
  build : List Bool → Ren → Native.Emit
  derives : ∀ l, Generates builders d s l t (build l)
  head : Nat × Root
  applied_eq : ∀ n, result head n = Root.after n t
  exits : List Root
  exits_eq : exits = Root.exits t
  inner : Root
  inner_eq : ∀ n, result (head.1,inner) n = Root.under n t
  relays : List Relay
  relays_eq : relays = Relay.table t
  freshElim : Bool
  freshElim_iff : freshElim = true ↔ FreshElim t

theorem Output.generated (x : Output d s t) (l) {z : Native.Target} (o : Native.Ops z.Out) :
    Generates o d s l t (x.build l .same o) := project (x.derives l) o

def Output.code (o : Output d s t) (l : List Bool) := Native.reify (o.build l)

theorem Output.emits (o : Output d s t) (l) : Emits d s l t (o.code l) := o.generated l (z := .instructions) Native.instructions

theorem Output.correct (x : Output d s t) (l r) {z : Native.Target} (o : Native.Ops z.Out) :
    x.build l r o = Native.model o ((x.code l).rename r) := by
  have h := (x.derives l).unique (interpret_emits (x.emits l))
  exact congrArg (fun b : Builder => b r o) h

def Output.emit (o : Output d s t) (l : List Bool) : Native.Fragment :=
  ⟨o.build l,o.correct l⟩

def Output.root (o : Output d s t) := result o.head 0

/-- The ownership projection is read only at the boundary of the term.
A lambda retains its own origin even when its body is an eliminator. -/
def Output.returnRoot (o : Output d s t) := if o.freshElim then Root.fresh else o.root

theorem Output.induction {k p m bs x} (o : Output d s (.elim k p m bs x)) :
    o.freshElim = true ↔ FreshArms p bs := o.freshElim_iff

theorem Output.root_eq (o : Output d s t) : o.root = Root.of t := o.applied_eq 0

private def single (r : Root) : Nat × Root := (0,r)

def args {α : Type} (pick : ∀ {t}, Output d s t → α) :
    {xs : List Expr} → Each (Output d s) xs → List α
  | _, .nil => []
  | _, .cons x xs => pick x :: args pick xs

theorem argsLen {α} (pick : ∀ {t}, Output d s t → α) {xs} (cs : Each (Output d s) xs) : (args pick cs).length = xs.length := by
  induction cs <;> simp_all [args]

private theorem argsAt {xs} (cs : Each (Output d s) xs) (l) :
    ∀ (i : Nat) b c, xs[i]? = some b → (args (fun x => x.build l) cs)[i]? = some c →
      Generates builders d s l b c := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro i b y h e
    cases i with
    | zero => cases h; cases e; exact c.derives l
    | succ i => exact ih i b y h e

private theorem argsBuild {xs} (cs : Each (Output d s) xs) l r {z : Native.Target} (o : Native.Ops z.Out) :
    args (fun x => x.build l r o) cs = (args (fun x => x.build l) cs).map (fun x => x r o) := by
  induction cs <;> simp_all [args]

private def exits : Routes → {xs : List Expr} → Each (Output d s) xs → List Root × List Relay × Bool
  | [],_,_ | _,_,.nil => ([],[],true)
  | bits::rs,_,.cons o os =>
    let (n,r) := supply o.inner bits
    let (roots,relays,all) := exits rs os
    let relay := if n = o.head.1 then r else .exit (result o.head n)
    (result o.head n :: roots,relay :: relays,decide (relayRoot relay = .fresh) && all)

private theorem relayOf (o : Output d s t) (bits : List Bool) :
    (if Root.arity bits = o.head.1 then bits.foldr Relay.add (.exit o.inner)
     else .exit (result o.head (Root.arity bits))) = Relay.of bits t := by
  unfold Relay.of
  rw [← o.inner_eq]
  unfold result
  split
  · rename_i e
    simp [e]
  · rename_i ne
    by_cases lt : Root.arity bits < o.head.1
    · simp only [lt,ite_true]; exact (relay_fixed _ _ (.inl rfl)).symm
    · simp only [lt,ite_false]; exact (relay_fixed _ _ (.inr rfl)).symm

private theorem exitsEq {xs} (cs : Each (Output d s) xs) (rs : Routes) :
    (exits rs cs).1 = List.zipWith (fun bits t => Root.after (Root.arity bits) t) rs xs ∧
    (exits rs cs).2.1 = List.zipWith Relay.of rs xs ∧
    ((exits rs cs).2.2 = true ↔ FreshArms rs xs) := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [exits,FreshArms]
  | @cons t ts c cs ih =>
    cases rs with
    | nil => simp [exits,FreshArms]
    | cons b rs =>
      have head : relayRoot (Relay.of b t) = afterArgs (parameters true b) t := by
        unfold Relay.of
        rw [relay_eq,← parameters_length true b,fold_under]
      simp only [exits,supply_eq,relayOf c b]
      simp only [c.applied_eq,List.zipWith_cons_cons,
        (ih rs).1,(ih rs).2.1,Bool.and_eq_true,decide_eq_true_eq,head,(ih rs).2.2,true_and]
      constructor
      · rintro ⟨a,h⟩ (_|i) _ _ tag pick
        · simp at tag pick; subst_vars; exact a
        · exact h i _ _ tag pick
      · exact fun h => ⟨h 0 _ _ rfl rfl,fun i => h (i+1)⟩

def fields {α : Type} (k : String) (empty : α) (pick : ∀ {t}, Output d s t → α) :
    List Field → {xs : List Expr} → Each (Output d s) xs → List α
  | [],_,_ | _,_,.nil => []
  | f::fs,_,.cons x xs =>
    (if (f.binding k).mode.live then pick x else empty) :: fields k empty pick fs xs

private theorem fieldsGenerate (k : String) (l fs) {xs} (cs : Each (Output d s) xs) :
    GeneratesFields builders d s l k fs xs (fields k builders.empty (fun x => x.build l) fs cs) := by
  induction cs generalizing fs with
  | nil => cases fs <;> exact .nil
  | cons c cs ih =>
    cases fs with
    | nil => exact .empty
    | cons f fs => exact .cons (c.derives l) (ih fs)

private theorem fieldsBuild (k : String) (l fs) (r : Ren) {z : Native.Target} (o : Native.Ops z.Out)
    {xs} (cs : Each (Output d s) xs) :
    fields k o.empty (fun x => x.build l r o) fs cs =
      (fields k builders.empty (fun x => x.build l) fs cs).map (fun x => x r o) := by
  induction cs generalizing fs with
  | nil => cases fs <;> rfl
  | cons x xs ih =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [fields,List.map_cons,ih,apply_ite (fun x : Builder => x r o)]; rfl

def slot (d : Yuta.Typing.Sig) (s : Scope) (i : Nat) : Output d s (.var i) :=
  ⟨fun l => if l[i]? == some true then builders.var i else builders.empty,
   fun _ => .slot,
   single (.slot i),by intro n; cases n <;> rfl,[],rfl,
   .slot i,by rintro (_|_) <;> rfl,[],rfl,false,by simp [FreshElim]⟩

def erased : Expr → Prop
  | .univ _ | .pi .. | .sigma .. | .fam .. => True
  | _ => False

def absent (d : Yuta.Typing.Sig) (s : Scope) (t : Expr) (er : erased t) : Output d s t :=
  ⟨fun _ => builders.empty,
   by intro l; cases t <;> first | contradiction | constructor,
   single .unknown,by intro n; cases t <;> first | contradiction | cases n <;> rfl,
    [],by cases t <;> first | contradiction | rfl,
    .unknown,by intro xs; cases t <;> first | contradiction | cases xs <;> rfl,
    [],by cases t <;> first | contradiction | rfl,
    false,by cases t <;> first | contradiction | simp [FreshElim]⟩

def lam {k b a e} (body : Output d (s.bind ⟨b,s.at_ a⟩) e) : Output d s (.lam k b a e) :=
  ⟨fun l => builders.fn (body.build (b.live::l)),
   fun _ => .lam (body.derives _),
   bindArg body.head,
    by rintro (_|n); exact rfl; rw [resultSucc,body.applied_eq]; rfl,
    body.exits,body.exits_eq,body.inner,by
      rintro (_|n)
      · rfl
      · change result (body.head.1+1,body.inner) (n+1) = Root.under n e
        simpa only [result,Nat.succ_lt_succ_iff,Nat.succ.injEq] using body.inner_eq n,
    [],rfl,false,by simp [FreshElim]⟩

/-- Both forms of application carry the same ownership metadata,
determined by the root of the result. -/
@[inline] private def application {f x} (root : Root) (eq : root = Root.of (.app f x))
    (build : List Bool → Builder)
    (proof : ∀ l, Generates builders d s l (.app f x) (build l)) : Output d s (.app f x) :=
  ⟨build,proof,single root,by rintro (_|n); exact eq; rfl,[],rfl,
    root,by rintro (_|_); exact eq; rfl,[],rfl,false,by simp [FreshElim]⟩

/-- Only a forwarded root needs the argument's ownership summary.
The summary never selects the operand of a call. -/
private def betaRoot {x} (arg : Thunk (Output d s x)) : Root → Root
  | .slot 0 => arg.get.root
  | .slot (i+1) => .slot i
  | r => r

private theorem betaRoot_eq {x} (arg : Thunk (Output d s x)) (r : Root) :
    betaRoot arg r = arg.get.root.put r := by
  cases r with
  | slot i => cases i <;> rfl
  | _ => rfl

def redex {k b a e x} (body : Output d (s.put b (s.at_ x)) e)
    (arg : Thunk (Output d s x)) : Output d s (.app (.lam k b a e) x) :=
  let root := betaRoot arg body.root
  have eq : root = Root.of (.app (.lam k b a e) x) := by
    rw [Root.beta,← body.root_eq,← arg.get.root_eq]; exact betaRoot_eq _ _
  have h := fun l => Generates.redex (k := k) (a := a) (b := b) (body.derives (b.live::l)) (arg.get.derives l)
  if use : betaDemand b e then
    let v := arg.get
    application root eq (fun l => builders.beta (body.build (b.live::l)) (v.build l))
      (fun l => by simpa only [use,ite_true] using h l)
  else
    application root eq (fun l => builders.beta (body.build (b.live::l)) builders.empty)
      (fun l => by simpa only [use,Bool.false_eq_true,ite_false] using h l)

/-- Select the operand once during emission. An erased call retains
neither the argument builder nor the delayed output that produces it. -/
def app {f x k b A B} (no : IsLambda f = false)
    (j : Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B))
    (a : Output d s f) (arg : Thunk (Output d s x)) :
    Output d s (.app f x) :=
  have h := fun l => Generates.app no j (a.derives l) (arg.get.derives l)
  if live : b.live then
    let v := arg.get
    application .unknown (Root.opaque no).symm (fun l => builders.call (a.build l) (v.build l))
      (fun l => by simpa only [live,ite_true] using h l)
  else
    application .unknown (Root.opaque no).symm (fun l => builders.call (a.build l) builders.empty)
      (fun l => by simpa only [live,Bool.false_eq_true,ite_false] using h l)

def pack {a x y b c A B} (j : Join (s.at_ a) (.sigma b c A B)) (u : Output d s x)
    (v : Output d s y) : Output d s (.pack a x y) :=
  ⟨fun l => builders.pair b.live c.live
     (if b.live then u.build l else builders.empty) (if c.live then v.build l else builders.empty),
   fun _ => .pack j (u.derives _) (v.derives _),
   single .fresh,by intro n; cases n <;> rfl,[],rfl,
   .fresh,by rintro (_|_) <;> rfl,[],rfl,false,by simp [FreshElim]⟩

def unpack {x m e l r A B} (j : Yuta.Typing.Types d s.ctx (s.at_ x) (.sigma l r A B))
    (a : Output d s x) (b : Output d ((s.bind ⟨l,A⟩).bind ⟨r,B⟩) e) :
    Output d s (.split x m e) :=
  ⟨fun l => builders.split (a.build l) (b.build (true::true::l)),
   fun _ => .unpack j (a.derives _) (b.derives _),
   single .unknown,by intro n; cases n <;> rfl,[],rfl,
   .unknown,by rintro (_|_) <;> rfl,[],rfl,false,by simp [FreshElim]⟩

def node {k i xs f row} (found : d.find k = some f) (tag : f.shape.rows[i]? = some row)
    (cs : Each (Output d s) xs) : Output d s (.intro k i xs) :=
  ⟨fun l r {_} o => o.node k i (fields k o.empty (fun x => x.build l r o) row.fields cs),
   by
     intro l
     simp only [fieldsBuild]
     exact .node found tag (fieldsGenerate _ l _ cs),
   single .fresh,by intro n; cases n <;> rfl,[],rfl,
   .fresh,by rintro (_|_) <;> rfl,[],rfl,false,by simp [FreshElim]⟩

def elim {k p m bs x} (cs : Each (Output d s) bs) (a : Output d s x) :
    Output d s (.elim k p m bs x) :=
  let summary := exits p cs
  ⟨fun l r {_} o => o.elim p (args (fun x => x.build l r o) cs) (a.build l r o),
   by
     intro l
     simp only [argsBuild]
     exact .elim (argsLen (fun x => x.build l) cs) (argsAt cs l) (a.derives _),
   single .unknown,by intro n; cases n <;> rfl,
    summary.1,(exitsEq cs p).1,.unknown,by rintro (_|_) <;> rfl,
    summary.2.1,(exitsEq cs p).2.1,summary.2.2,(exitsEq cs p).2.2⟩

end Direct
end Surface.Machine

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Surface.Machine Surface.Machine.Direct
open Yuta.Typing (Each)

/-- Usage already carries every premise needed for generation, even under
a definition. No well-formedness of the ambient signature or type inference
is needed. This is a proof, not a second executable traversal. -/
theorem Admit.output {D : Fams} {S : Scope} {live t u} (ad : Admit D S live t u) :
    Nonempty (Output D.sig S t) := by
  induction ad using Admit.induct
    (motive_2 := fun S _ _ xs _ _ => Nonempty (Each (Output D.sig S) xs))
    (motive_3 := fun S _ _ _ cs _ _ =>
      Nonempty (Each (Output D.sig S) ((cs.map Prod.snd).map Prod.snd))) with
  | var => exact ⟨slot _ _ _⟩
  | univ | pi | sigma | fam => exact ⟨absent _ _ _ trivial⟩
  | lam _ _ _ _ _ body => exact body.elim fun b => ⟨Direct.lam b⟩
  | redex _ _ _ _ _ _ _ _ _ arg body =>
    exact body.elim fun b => arg.elim fun x => ⟨Direct.redex b (.pure x)⟩
  | app no j _ _ _ fn arg => exact fn.elim fun f => arg.elim fun x => ⟨Direct.app no j f (.pure x)⟩
  | pack j _ _ _ _ _ _ left right =>
    exact left.elim fun x => right.elim fun y => ⟨Direct.pack j x y⟩
  | split j _ _ _ _ _ x _ body => exact x.elim fun a => body.elim fun b => ⟨unpack j a b⟩
  | intro found tag _ _ fields => exact fields.elim fun cs => ⟨node found tag cs⟩
  | elim _ lp lb _ _ _ _ x arms =>
    rw [List.map_snd_zip (by simp; omega),List.map_snd_zip (by omega)] at arms
    exact x.elim fun a => arms.elim fun cs => ⟨Direct.elim cs a⟩
  | nil | empty => exact ⟨.nil⟩
  | cons _ _ _ x xs | branch _ _ _ x xs =>
    exact x.elim fun a => xs.elim fun as' => ⟨.cons a as'⟩

end Yuta.Admission

/-- All demands, bills and typing conversions of the same source select
the same builder, even before a target, slot mask or renaming is chosen. -/
theorem Surface.Machine.Direct.Output.build_unique
    {d s t} (x y : Surface.Machine.Direct.Output d s t) : x.build = y.build :=
  funext fun l => (x.derives l).unique (y.derives l)

namespace Yuta.Admission
open Yuta.Term Surface.Machine

/-- One witness serves all targets. The graph on a usage derivation is
completely determined, including its negative direction. -/
theorem Admit.generation {D : Fams} {S : Scope} {live t u} (ad : Admit D S live t u) :
    ∃ out : Direct.Output D.sig S t,
      ∀ (l : List Bool) {z : Native.Target} (o : Native.Ops z.Out) (f : z.Out),
        Generates o D.sig S l t f ↔ out.build l .same o = f := by
  obtain ⟨out⟩ := ad.output
  exact ⟨out,fun l _ o _ => ⟨(out.generated l o).unique,fun e => e ▸ out.generated l o⟩⟩

end Yuta.Admission
