import Yuta.Ownership_ExecutionIssuedParallel

/-! Interpret the existing environment in Prop. No access masks, ticket
vectors or runtime changes to Direct.Output. The proof does not grant
ownership of a transitive referent merely because a slot was read. -/
namespace Yuta.Admission.FrameIssue
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine IssuedOnly
open Research.Ownership (Addr Heap active)
open YutaUsage (Grant)
variable {D : Fams} {S : Scope} {t : Expr} {u v : Uses} {live : List Bool}
  {g : List Value} {r : Sub} {i : Nat}
local notation "lin" => Grant.linear
local notation "loan" => Grant.reuse

/-- Same slot positions, values and substitution. Only the obligation to
supply a live value changes. -/
abbrev Input (D : Fams) (live : List Bool) (g : List Value) (S : Scope)
    (r : Sub) (t : Expr) (u : Uses) :=
  Frame D true live g S r (Asked S t u)

theorem project {x} (fr : Input D live g S r t u)
    (reads : ∀ j, Surface.Machine.Reads x j → Surface.Machine.Reads t j)
    (pays : ∀ j, used v j → used u j) :
    Input D live g S r x v :=
  fr.use id fun _ j a => ⟨pays j a.1,reads j a.2.1,a.2.2⟩

variable (h : Heap) (owner : Addr → Option Nat)
local notation "piece" => Ledger.piece (active h) owner

/-- A child that actually reads a private name receives the corresponding
tickets. A shared ticket remains with the caller. -/
theorem access {x} (fr : Input D live g S r x u) (a : Asked S x u i)
    (pay : used u i → used v i) :
    live[i]? = some true ∧
    (∃ w, g[i]? = some w ∧ Holds D true w (run r (S.sub i))) ∧
    (∀ p, owner p = some i → piece v p = active h p) ∧
    (∀ p, owner p = none → piece v p = none ∧ Ledger.common (active h) owner p = active h p) := by
  obtain ⟨e,lt⟩ := fr.slot i rfl a
  refine ⟨e,⟨g[i],List.getElem?_eq_getElem lt,fr.full i _ rfl a (List.getElem?_eq_getElem lt)⟩,?_,?_⟩
  · intro p hp
    have n := pay a.1
    unfold used at n
    simp [Ledger.piece,hp,n]
  · intro p hp
    simp [Ledger.piece,Ledger.common,hp]

def Partition (S : Scope) (u v : Uses) : Prop :=
  Research.Ownership.Join (piece u) (piece v) (Ledger.privatePart (active h) owner) ∧
  Research.Ownership.Join (piece v) (piece u) (Ledger.privatePart (active h) owner) ∧
  Research.Ownership.Valid h (Ledger.privatePart (active h) owner) (Ledger.common (active h) owner) ∧
  ∀ j m, S.names[j]? = some m → used u j → used v j → m = loan

variable (valid : ∀ p j, owner p = some j → S.names[j]? = some lin)
include valid in
theorem divide (cap : Budget S.frame (plus u v)) : Partition h owner S u v := by
  obtain ⟨j,k⟩ := Ledger.split cap h owner valid
  exact ⟨j,j.comm,k,fun _ _ m => overlap cap m⟩

include valid in
theorem pair {a x y} (ad : Admit D S true (.pack a x y) u)
    (cap : Budget S.frame u) (fr : Input D live g S r (.pack a x y) u) :
    ∃ (b c : Grant) (l q : Uses),
      Admit D S b.consumes x l ∧ Admit D S c.consumes y q ∧
      u = plus (times b.weight l) (times c.weight q) ∧
      Partition h owner S (times b.weight l) (times c.weight q) ∧
      (b.live → Input D live g S r x l) ∧
      (c.live → Input D live g S r y q) := by
  cases ad with
  | usePack _ _ l q _ _ =>
    refine ⟨_,_,_,_,l,q,rfl,divide h owner valid cap,?_,?_⟩
    · exact fun e => project fr (fun _ a => readsPack.mpr (.inr (.inl a)))
        fun _ z => (z.scale e).left
    · exact fun e => project fr (fun _ a => readsPack.mpr (.inr (.inr a)))
        fun _ z => (z.scale e).right

include valid in
theorem call {f x} (no : IsLambda f = false) (ad : Admit D S true (.app f x) u)
    (cap : Budget S.frame u) (fr : Input D live g S r (.app f x) u) :
    ∃ (b : Grant) (l q : Uses),
      Admit D S true f l ∧ Admit D S b.consumes x q ∧
      u = plus l (times b.weight q) ∧
      Partition h owner S l (times b.weight q) ∧
      Input D live g S r f l ∧ (b.live → Input D live g S r x q) := by
  cases ad with
  | useRedex => cases no
  | useApp _ _ l q _ =>
    refine ⟨_,_,_,l,q,rfl,divide h owner valid cap,?_,?_⟩
    · exact project fr (fun _ a => (readsApp no).mpr (.inl a)) fun _ z => z.left
    · exact fun e => project fr (fun _ a => (readsApp no).mpr (.inr a))
        fun _ z => (z.scale e).right

/-- A suffix may have zero charge for a slot already sent to an earlier
field. The upper bound, unlike exact Budget, descends to every suffix. -/
def Affine (u : Uses) := ∀ p j, owner p = some j → (u j).get 1 ≠ .many

theorem down (a : Affine owner (plus u v)) : Affine owner v := by
  intro p j e
  have k := a p j e
  change (u j).get 1 + (v j).get 1 ≠ .many at k
  revert k
  cases (u j).get 1 <;> cases (v j).get 1 <;> decide

theorem localJoin (a : Affine owner (plus u v)) :
    Research.Ownership.Join (piece u) (piece v) (piece (plus u v)) := by
  intro p
  cases e : owner p with
  | none => simp [Ledger.piece,e]
  | some j =>
    have k := a p j e
    change (u j).get 1 + (v j).get 1 ≠ .many at k
    simp only [Ledger.piece,e,plus,show (u j + v j).get 1 = (u j).get 1 + (v j).get 1 from rfl]
    cases x : (u j).get 1 <;> cases y : (v j).get 1 <;> rw [x,y] at k <;>
      first | contradiction | (left; constructor <;> rfl) | (right; constructor <;> rfl)

/-- A proposition over the existing telescope and arguments. No list
of rights is allocated, even for a constructor of unbounded arity. -/
def FieldInputs (D : Fams) (live : List Bool) (g : List Value) (S : Scope) (r : Sub) :
    List Grant → List Expr → Uses → Prop
  | [],[],u => u = zero ∧ ∀ p, piece u p = none
  | b::bs,x::xs,u => ∃ l q,
      Admit D S b.consumes x l ∧ u = plus (times b.weight l) q ∧
      (b.live → Input D live g S r x l) ∧
      Research.Ownership.Join (piece (times b.weight l)) (piece q) (piece u) ∧
      FieldInputs D live g S r bs xs q
  | _,_,_ => False

theorem fields {ms xs} (ad : Hands D S true ms xs u) (a : Affine owner u)
    (fr : ∀ x ∈ xs, Input D live g S r x u) :
    FieldInputs h owner D live g S r ms xs u := by
  induction xs generalizing ms u with
  | nil =>
    cases ad
    rw [FieldInputs]
    refine ⟨rfl,fun p => ?_⟩
    cases e : owner p <;> simp [Ledger.piece,e,zero,show (0 : Count).get 1 = 0 from rfl]
  | cons x xs ih =>
    cases ad with
    | useCons l _ q =>
      rw [FieldInputs]
      refine ⟨_,_,l,rfl,?_,localJoin h owner a,ih q (down owner a) ?_⟩
      · exact fun e => project (fr x (by simp)) (fun _ => id) fun _ z => (z.scale e).left
      · exact fun y m => project (fr y (List.mem_cons_of_mem _ m)) (fun _ => id) fun _ z => z.right

include valid in
theorem node {key j xs} (ad : Admit D S true (.intro key j xs) u)
    (cap : Budget S.frame u) (fr : Input D live g S r (.intro key j xs) u) :
    ∃ f row, D.sig.find key = some f ∧ f.shape.rows[j]? = some row ∧
      FieldInputs h owner D live g S r ((row.fields.map (Field.binding key)).map Binder.mode) xs u ∧
      piece u = Ledger.privatePart (active h) owner := by
  have one : ∀ p i, owner p = some i → (u i).get 1 = .once := by
    intro p i e
    rw [(cap i ⟨lin,.univ 0⟩ (by simp [Scope.frame,valid p i e])).exact rfl]
    rfl
  have a : Affine owner u := fun p i e => by rw [one p i e]; decide
  have whole : piece u = Ledger.privatePart (active h) owner := by
    funext p
    cases e : owner p with
    | none => simp [Ledger.piece,Ledger.privatePart,e]
    | some j => simp [Ledger.piece,Ledger.privatePart,e,one p j e,show (0 : YutaUsage.Q) = .none from rfl]
  cases ad with
  | useIntro found tag args _ =>
    exact ⟨_,_,found,tag,fields h owner args a (fun x m =>
      project fr (fun _ e => readsIntro.mpr ⟨x,m,e⟩) (fun _ => id)),whole⟩

/-- The two observations of the same slot are disjoint for private
names. This does not claim that two immutable aliases are disjoint. -/
theorem shared {x y} {m : Grant} (cap : Budget S.frame (plus u v))
    (atSlot : S.names[i]? = some m) (a : Asked S x u i) (b : Asked S y v i) :
    m = loan := overlap cap atSlot a.1 b.1

include valid in
theorem borrowed (slot : S.names[i]? = some loan) : ∀ p, owner p ≠ some i := by
  intro p e
  have a := valid p i e
  rw [slot] at a
  contradiction

/-- Only the original liveness vector and values are passed. No budget,
heap or ownership parameter survives at runtime. -/
def launch (q : Issued D S t) (live : List Bool) (g : List Value) (rev : Bool)
    (fuel : Nat) := Fork.parallelAt rev fuel g (q.output.code live)

theorem launch_eq (q : Issued D S t) (rev : Bool) (n : Nat) :
    launch q live g rev n = evalAt n g (q.output.code live) := Fork.parallel_eq ..

/-- Works for open terms under any well-typed closing substitution.
The same proof applies at a child, not just at a whole module. -/
theorem output (ok : Ready D.sig) (o : Direct.Output D.sig S t) {a}
    (ty : Types D.sig S.ctx (S.at_ t) a) (ad : Admit D S true t u)
    (fr : Input D live g S r t u) (rev : Bool) :
    Runs (fun n => Fork.parallelAt rev n g (o.code live))
      (Holds D true · (run r (S.at_ t))) := by
  have j := Yuta.Typing.substitution ok.tidy ty fr.typed
  have sn := Yuta.Typing.rawSN ok .nil j
  simp only [Fork.parallel_eq]
  exact (allAt (D := D) ok.tidy sn.below.transGen).1 true live g S r u t _ _
    (runPlace r S.sub t).symm (o.emits live) j ad fr

theorem issued (ok : Ready D.sig) (q : Issued D S t)
    (fr : Input D live g S r t q.cost.den) (rev : Bool) :
    Runs (launch q live g rev) (Holds D true · (run r (S.at_ t))) :=
  output ok q.output q.typed q.admit fr rev

/-- A caller can discard the cost after checking. Only the ordinary
machine code remains; even the activation record is supplied later. -/
def compile (d : Surface.Kernel) (t a : Expr) : Option Code :=
  (d.compileCall t a).map (·.program)

theorem accepted (d : Surface.Kernel) (t a : Expr) :
    (compile d t a).isSome = d.accepts t a := by
  rw [compile,Option.isSome_map]
  exact Bool.eq_iff_iff.mpr (d.compileCall_iff t a)

theorem compiled {d : Surface.Kernel} {a c}
    (hit : compile d t a = some c) :
    ∃ q : Issued d.fams d.module.scope (d.entry t),
      c = q.output.code (d.module.scope.names.map (·.live)) ∧
      ∀ g r rev, Input d.fams (d.module.scope.names.map (·.live)) g
        d.module.scope r (d.entry t) q.cost.den →
        Runs (fun n => Fork.parallelAt rev n g c)
          (Holds d.fams true · (run r (d.module.scope.at_ (d.entry t)))) := by
  obtain ⟨⟨body,eq,q,_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  subst body
  exact ⟨q,rfl,fun _ _ rev fr => issued d.log.tabled.table.2.ready q fr rev⟩

/-- Characterize the direct children of the three independent forms.
Other forms, in particular visible beta redexes, have no fork claim. -/
def Distributed (D : Fams) (S : Scope) (live : List Bool) (g : List Value) (r : Sub)
    (u : Uses) : Expr → Prop
  | .pack _ x y =>
    ∃ (b c : Grant) (l q : Uses),
      Admit D S b.consumes x l ∧ Admit D S c.consumes y q ∧
      u = plus (times b.weight l) (times c.weight q) ∧
      Partition h owner S (times b.weight l) (times c.weight q) ∧
      (b.live → Input D live g S r x l) ∧ (c.live → Input D live g S r y q)
  | .app f x => IsLambda f = false →
    ∃ (b : Grant) (l q : Uses),
      Admit D S true f l ∧ Admit D S b.consumes x q ∧
      u = plus l (times b.weight q) ∧ Partition h owner S l (times b.weight q) ∧
      Input D live g S r f l ∧ (b.live → Input D live g S r x q)
  | .intro key j xs =>
    ∃ f row, D.sig.find key = some f ∧ f.shape.rows[j]? = some row ∧
      FieldInputs h owner D live g S r ((row.fields.map (Field.binding key)).map Binder.mode) xs u ∧
      piece u = Ledger.privatePart (active h) owner
  | _ => True

include valid in
theorem combined (ok : Ready D.sig) (q : Issued D S t)
    (fr : Input D live g S r t q.cost.den) :
    Distributed h owner D S live g r q.cost.den t ∧
    Emits D.sig S live t (q.output.code live) ∧
    ∀ rev, Runs (launch q live g rev) (Holds D true · (run r (S.at_ t))) := by
  refine ⟨?_,q.output.emits live,issued ok q fr⟩
  cases t with
  | pack => exact pair h owner valid q.admit q.budget fr
  | app => exact fun no => call h owner valid no q.admit q.budget fr
  | intro => exact node h owner valid q.admit q.budget fr
  | _ => trivial

#print axioms combined
#print axioms compiled
#print axioms access
#print axioms accepted
#print axioms shared
end Yuta.Admission.FrameIssue
