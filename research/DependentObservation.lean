import Yuta.Kernel.Minimality
import Yuta.Kernel.Tables
import research.Information

/-! Typed observations indexed by a dependent context and a usage vector.
The written bill is preserved by placement. The bill for actual variables
changes under substitution. Both are checked independently. -/
namespace Yuta.DependentObservation
open Term Admission Typing Metatheory
variable {D : Fams} {g h k : Ctx} (ok : Ready D.sig)
variable {u v w : Uses}

include ok in
/-- Placement changes the types and environment, not the written bill.
The resource policy for the placed term is checked by the caller. -/
theorem moveChecked {S : Admission.Scope} {t A : Expr} {s : Metatheory.Sub}
    (j : TermOK D S t A u) (m : Moved D s S.ctx g) :
    TermOK D (S.map s g) t A u := by
  have e := (Judgment.move (S := S) (t := t) (live := true) (u := u)
    (A := S.at_ A) ok ⟨j.1,j.2.1⟩ m).1
  exact ⟨by rw [atMap s g A]; exact e.1,e.2,j.2.2⟩

open YutaUsage (rank)

/-- Exactly the bills for which the placement bound determines every channel.
This quantifies over the bound alone, independently of term realizability. -/
theorem within_exact_iff (u : Uses) :
    (∀ w, Within w u → w = u) ↔ ∀ i, rank ((u i).get 0) ≤ 1 := by
  constructor
  · intro h
    let cap : YutaUsage.Q → YutaUsage.Q := fun x => if rank x ≤ 1 then x else 1
    have small (x) : Usage.Small (cap x) x := by cases x <;> decide
    let w : Uses := fun i => ⟨fun c => cap ((u i).get c),by
      intro c d le
      have ord := (u i).ordered c d le
      unfold cap
      have : rank 1 = 1 := rfl
      split <;> split <;> omega⟩
    rw [← h w (fun _ _ => small _)]
    intro i
    change rank (cap ((u i).get 0)) ≤ 1
    unfold cap
    split
    · assumption
    · exact Nat.le_refl _
  · intro h w k
    funext i
    apply YutaUsage.Grade.ext
    intro c
    exact (k i c).2 (Nat.le_trans ((u i).ordered 0 c (Nat.zero_le _)) (h i))

include ok in
/-- A typed placement with no unbounded demand needs no independent spending proof. -/
theorem spentExact {S : Admission.Scope} {t A : Expr} {F : Uses → Uses}
    (j : TermOK D S t A u) (p : Admission.Pays D S F) (e : F u = v)
    (hi : Usage.Upper (frame D.sig S.ctx) v) (finite : ∀ i, rank ((v i).get 0) ≤ 1) :
    Spends (flat D.sig) S.ctx (S.at_ t) v := by
  obtain ⟨w,h,k⟩ := j.2.1.pays ok rfl ⟨_,j.1⟩ p j.2.2.upper (e.symm ▸ hi)
  rw [e] at k
  exact ((within_exact_iff v).mpr finite w k) ▸ h

abbrev Input (D : Fams) (g : Ctx) := {s : Metatheory.Sub // Moved D s g []}

/-- Both resource disciplines use the same substitution on closed inputs. -/
def push {s : Metatheory.Sub} (m : Moved D s h g) (x : Input D g) : Input D h :=
  ⟨run x.val ∘ s,m.then ok x.property⟩

section
variable {X Y Z : Type} {l : Input D g → X} {r : Input D h → Y} {p : Input D k → Z}
  {s t : Metatheory.Sub}

def liftOp (m : Moved D s h g) (safe : Information.Keeps l (r ∘ push ok m)) :
    Quotient (Information.indist l) → Quotient (Information.indist r) :=
  Quotient.lift (fun x => Information.minimal r (push ok m x))
    (fun x y e => Quotient.sound (safe x y e))

theorem lift_comp (m : Moved D s h g) (n : Moved D t k h)
    (a : Information.Keeps l (r ∘ push ok m)) (b : Information.Keeps r (p ∘ push ok n))
    (c : Information.Keeps l (p ∘ push ok (n.then ok m))) :
    liftOp ok _ c = liftOp ok n b ∘ liftOp ok m a := by
  apply Information.unique
  intro x
  exact congrArg (Information.minimal p)
    (show push ok (n.then ok m) x = push ok n (push ok m x) from
      Subtype.ext (funext fun i => runRun x.val s (t i)))

theorem lift_id (m : Moved D .var g g) (a : Information.Keeps l (l ∘ push ok m)) :
    liftOp ok m a = id := by
  apply Information.unique
  intro x
  exact congrArg (Information.minimal l)
    (show push ok m x = x from Subtype.ext (funext fun i => runVar x.val i))

end

/-- A substitution fills the target context from the source. Only the
chosen target bill has to be transported. -/
structure Op (D : Fams) (g : Ctx) (u : Uses) (h : Ctx) (v : Uses) where
  sub : Metatheory.Sub
  moved : Moved D sub h g
  pay : ∀ {t}, Spends (flat D.sig) h t v → Spends (flat D.sig) g (run sub t) u
  budget : Budget (frame D.sig g) u

def fromPartial {s : Metatheory.Sub} {F : Uses → Uses}
    (m : Moved D s h g) (p : Partial (flat D.sig) s h g F)
    (src : Budget (frame D.sig g) (F v)) (dst : Budget (frame D.sig h) v) :
    Op D g (F v) h v :=
  ⟨s,m,fun j => spendSub ok.tidy (flatClosed _) j p dst.upper,src⟩

/-- A dependent binder with any grant, including erased and copied.
The input bill is computed, not supplied as a separate transformation. -/
def argument {b : Binder} {x : Expr} (formed : Typing.Formed D.sig g)
    (ty : Types D.sig g x b.ty) (give : Gives D.sig g b.mode x) (sh : Shown D g x)
    (paid : b.mode.consumes = true → Spends (flat D.sig) g x u)
    (hi : Usage.Upper (frame D.sig g) (times b.mode.weight u))
    (src : Budget (frame D.sig g) (Usage.replaceTop u v))
    (dst : Budget (frame D.sig (b::g)) v) :
    Op D g (Usage.replaceTop u v) (b::g) v :=
  fromPartial ok (plugMoved formed ty give sh) (plugOne ty paid hi) src dst

/-- With no ambient resources, checking the new slot is sufficient.
The actual use need not equal the maximum permitted by the grant. -/
def closedArgument (closed : D.sig.holes = []) {b : Binder} {x : Expr}
    (ty : Types D.sig [] x b.ty) (give : Gives D.sig [] b.mode x)
    (sh : Shown D [] x)
    (paid : b.mode.consumes = true → Spends (flat D.sig) [] x u)
    (fits : YutaUsage.Fits b.mode (v 0)) :
    Op D [] (Usage.replaceTop u v) [b] v := by
  apply argument ok .nil ty give sh paid
  · simp [Usage.Upper,frame,resources,flat,closed]
  · simp [Budget,frame,resources,flat,closed]
  · simp only [frame,resources,flat,closed,List.map_nil,List.append_nil]
    rintro (_|i) c e
    · have eq : b = c := Option.some.inj e
      exact eq ▸ fits
    · simp at e

def identity (f : Typing.Formed D.sig g) (p : Budget (frame D.sig g) u) : Op D g u g u :=
  ⟨.var,(Renamed.same f Retypes.refl).moved,fun j => by rw [idRun]; exact j,p⟩

def compose (a : Op D g u h v) (b : Op D h v k w) : Op D g u k w :=
  ⟨run a.sub ∘ b.sub,b.moved.then ok a.moved,
    fun j => by rw [← runRun]; exact a.pay (b.pay j),a.budget⟩

structure Test (D : Fams) (g : Ctx) (u : Uses) where
  names : List YutaUsage.Grant
  sub : Metatheory.Sub
  body : Expr
  result : Expr
  bill : Uses
  checked : TermOK D ⟨names,g,sub⟩ body result bill
  spent : Spends (flat D.sig) g (place sub body) u
  budget : Budget (frame D.sig g) u

def pull (a : Op D g u h v) (q : Test D h v) : Test D g u where
  names := q.names
  sub := run a.sub ∘ q.sub
  body := q.body
  result := q.result
  bill := q.bill
  budget := a.budget
  spent := by rw [← runPlace]; exact a.pay q.spent
  checked := moveChecked ok q.checked a.moved

def advance (a : Op D g u h v) (x : Input D g) : Input D h :=
  push ok a.moved x

def resultAt (q : Test D g u) (x : Input D g) := run x.val (place q.sub q.result)
def valueAt (q : Test D g u) (x : Input D g) := run x.val (place q.sub q.body)

include ok in
theorem typed (q : Test D g u) (x : Input D g) :
    Types D.sig [] (valueAt q x) (resultAt q x) :=
  Typing.substitution ok.tidy q.checked.1 x.property.typed

theorem fusion (a : Op D g u h v) (q : Test D h v) (x : Input D g) :
    resultAt (pull ok a q) x = resultAt q (advance ok a x) ∧
    valueAt (pull ok a q) x = valueAt q (advance ok a x) ∧
    (pull ok a q).bill = q.bill := by
  simp only [resultAt,valueAt,pull,advance,push,← runPlace,runRun,and_self]

variable {O : Type} (read : Expr → Expr → O)
def see (u : Uses) (x : Input D g) (q : Test D g u) :=
  read (resultAt q x) (valueAt q x)

section Minimum
open Minimality
open scoped Minimality.Facts

/-- Pairwise savings can be combined into one least solution when the
facts are finite. The candidate space need not be finite. -/
theorem finite_least_iff {C I : Type} (P : C → Prop) (has : C → I → Prop)
    (items : List I) (all : ∀ i, i ∈ items) (seed : ∃ c, P c) :
    (∃ c, Least P has c) ↔
      ∀ a, P a → ∀ b, P b → ∃ c, P c ∧ has c ≤ has a ∧ has c ≤ has b := by
  constructor
  · rintro ⟨c,h⟩ a ha b hb
    exact ⟨c,h.1,h.2 a ha,h.2 b hb⟩
  intro merge
  suffices ∀ xs : List I, ∃ c, P c ∧ ∀ i ∈ xs, has c i → required P has i by
    obtain ⟨c,h,k⟩ := this items
    exact ⟨c,h,fun d hd i e => k i (all i) e d hd⟩
  intro xs
  induction xs with
  | nil =>
    obtain ⟨c,h⟩ := seed
    exact ⟨c,h,by simp⟩
  | cons i xs ih =>
    obtain ⟨a,ha,k⟩ := ih
    by_cases r : required P has i
    · exact ⟨a,ha,fun j m e => (List.mem_cons.mp m).elim
        (fun eq => eq.symm ▸ r) (fun l => k j l e)⟩
    unfold required at r
    obtain ⟨b,neg⟩ := Classical.not_forall.mp r
    obtain ⟨hb,no⟩ := Classical.not_imp.mp neg
    obtain ⟨c,hc,ca,cb⟩ := merge a ha b hb
    refine ⟨c,hc,fun j m e => ?_⟩
    rcases List.mem_cons.mp m with rfl | mem
    · exact absurd (cb _ e) no
    · exact k j mem (ca j e)

/-- Each declared resource has two channels, each with thresholds 1 and ω. -/
def charge (n : Nat) (v : Uses) (i : Fin n × Fin 2 × Fin 2) :=
  i.2.2.val < rank ((v i.1.val).get i.2.1)

theorem charge_iff (n : Nat) :
    charge n u ≤ charge n v ↔ ∀ i : Fin n, ∀ c, rank ((u i.val).get c) ≤ rank ((v i.val).get c) := by
  constructor
  · intro h i c
    apply Nat.le_of_not_gt
    intro lt
    let threshold : Fin 2 := ⟨_,Nat.lt_of_lt_of_le lt (YutaUsage.rank_le _)⟩
    exact Nat.lt_irrefl _ (h (i,c,threshold) lt)
  · rintro h ⟨i,c,l⟩ e
    exact Nat.lt_of_lt_of_le e (h i c)

/-- Preserve the answer for every well-typed instantiation. -/
def realizes (D : Fams) (g : Ctx) (answer : Input D g → O) (v : Uses) :=
  ∃ t : Test D g v, ∀ x, see read v x t = answer x

include ok in
/-- The placement theorem supplies a starting implementation, even for ω.
Only actual frame entries are compared. -/
theorem least_placement_iff {S : Admission.Scope} {t A : Expr} {F : Uses → Uses}
    (j : TermOK D S t A u) (p : Admission.Pays D S F)
    (budget : Budget (frame D.sig S.ctx) (F u)) :
    let answer := fun x : Input D S.ctx => read (run x.val (S.at_ A)) (run x.val (S.at_ t))
    let P := realizes read D S.ctx answer
    let cost := charge (frame D.sig S.ctx).length
    (∃ w, Least P cost w) ↔
      ∀ a, P a → ∀ b, P b → ∃ c, P c ∧ cost c ≤ cost a ∧ cost c ≤ cost b := by
  intro answer P cost
  obtain ⟨w,h,k⟩ := j.2.1.pays ok rfl ⟨_,j.1⟩ p j.2.2.upper budget.upper
  let test : Test D S.ctx w := ⟨S.names,S.sub,t,A,u,j,h,budget.within k⟩
  apply finite_least_iff P cost
    ((List.finRange _).flatMap fun i => (List.finRange 2).flatMap fun c =>
      (List.finRange 2).map fun l => (i,c,l)) _ ⟨w,test,fun _ => rfl⟩
  rintro ⟨i,c,l⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨c,List.mem_finRange _,List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩⟩⟩

/-- Reaching the binder lower bounds certifies optimality even against
tests with unrelated bodies, environments and written bills. -/
theorem least_of_low (q : Test D g u)
    (low : ∀ i : Fin (frame D.sig g).length, u i.val = ((frame D.sig g).get i).mode.low) :
    Least (realizes read D g (fun x => see read u x q)) (charge (frame D.sig g).length) u := by
  refine ⟨⟨q,fun _ => rfl⟩,?_⟩
  rintro v ⟨t,_⟩
  apply (charge_iff _).mpr
  intro i c
  rw [low i]
  exact ((Budget.iff_fin.mp t.budget i) c).1

/-- Reuse permits silence, but reading the variable itself still costs one. -/
theorem reuse_gap (closed : D.sig.holes = []) (A : Expr) :
    let ctx : Ctx := [⟨.reuse,A⟩]
    Budget (frame D.sig ctx) zero ∧
    Spends (flat D.sig) ctx (.var 0) (delta 0) ∧
    ¬ Spends (flat D.sig) ctx (.var 0) zero := by
  intro ctx
  refine ⟨?_,.var (b := ⟨.reuse,A⟩) rfl,?_⟩
  · rintro (_|i) b h <;> simp [ctx,frame,resources,flat,closed] at h
    subst b
    exact (by decide : YutaUsage.Fits .reuse 0)
  · intro h
    generalize e : zero = u at h
    cases h
    exact absurd (congrArg (fun d : YutaUsage.D => d.get 0) (congrFun e 0)) (by decide)

/-- On the same frame, a universe observation attains zero for any reader. -/
theorem reuse_constant (closed : D.sig.holes = []) (A : Expr) :
    let ctx : Ctx := [⟨.reuse,A⟩]
    Least (realizes read D ctx (fun _ => read (.univ 1) (.univ 0)))
      (charge (frame D.sig ctx).length) zero := by
  intro ctx
  let q : Test D ctx zero := ⟨[],.var,.univ 0,.univ 1,zero,
    ⟨.univ,.useUniv,Yuta.Typing.Budget.nil⟩,.univ,(reuse_gap closed A).1⟩
  have e : (fun x => see read zero x q) = (fun _ => read (.univ 1) (.univ 0)) := by
    funext x
    simp [see,valueAt,resultAt,q,place,run,mapVars]
  rw [← e]
  apply least_of_low read q
  have fr : frame D.sig ctx = ctx := by simp [frame,resources,flat,closed]
  rw [fr]
  intro i
  change Fin 1 at i
  have only : i = 0 := by omega
  subst i
  rfl

end Minimum


abbrev Rep (D : Fams) (g : Ctx) (u : Uses) :=
  Quotient (Information.indist (see (D := D) (g := g) read u))

def encode (u : Uses) (x : Input D g) : Rep read D g u :=
  Information.minimal (see read u) x

theorem respects (a : Op D g u h v) {x y : Input D g}
    (e : see read u x = see read u y) :
    see read v (advance ok a x) = see read v (advance ok a y) := by
  funext q
  have l := fusion ok a q x
  have r := fusion ok a q y
  simpa only [see,l.1,l.2.1,r.1,r.2.1] using congrFun e (pull ok a q)

def perform (a : Op D g u h v) : Rep read D g u → Rep read D h v :=
  liftOp ok a.moved (fun _ _ e => respects ok read a e)

theorem unique (a : Op D g u h v) (f : Rep read D g u → Rep read D h v) :
    f = perform ok read a ↔ ∀ x, f (encode read u x) = encode read v (advance ok a x) :=
  ⟨fun h _ => by rw [h]; rfl,fun h => Information.unique h⟩

theorem perform_comp (a : Op D g u h v) (b : Op D h v k w) :
    perform ok read (compose ok a b) = perform ok read b ∘ perform ok read a :=
  lift_comp ok a.moved b.moved _ _ _

theorem perform_id (f : Typing.Formed D.sig g) (p : Budget (frame D.sig g) u) :
    perform ok read (identity f p) = id :=
  lift_id ok (identity f p).moved _

/-- All further substitutions are covered by composition. The identity
witnesses necessity on a formed, budgeted context. -/
theorem future_iff (f : Typing.Formed D.sig g) (p : Budget (frame D.sig g) u)
    (x y : Input D g) :
    encode read u x = encode read u y ↔
    ∀ {h v} (a : Op D g u h v) (q : Test D h v),
      see read v (advance ok a x) q = see read v (advance ok a y) q := by
  rw [encode,encode,Information.minimal_iff]
  constructor
  · intro e h v a q
    exact congrFun (respects ok read a e) q
  · intro e
    have same (z : Input D g) : advance ok (identity f p) z = z :=
      Subtype.ext (funext fun i => runVar z.val i)
    funext q
    simpa only [same] using e (identity f p) q

/-- The instantiated dependent codomain is exactly ordinary substitution. -/
theorem instantiate {b : Binder} {x : Expr} (q : Test D (b::g) v)
    (a : Op D g u (b::g) v) (eq : a.sub = Metatheory.plug [x]) :
    place (pull ok a q).sub (pull ok a q).result =
      Term.subst [x] (place q.sub q.result) := by
  simp only [pull,← runPlace]
  rw [eq,runPlug]

def conversion : Setoid Expr :=
  ⟨Join,Join.refl,Join.symm,Join.trans⟩

def typeCode (A : Expr) := Quotient.mk conversion A

theorem type_iff (q : Test D g u) :
    (∃ r : Rep read D g u → Quotient conversion,
      ∀ x, r (encode read u x) = typeCode (resultAt q x)) ↔
    ∀ x y : Input D g, see read u x = see read u y → Join (resultAt q x) (resultAt q y) := by
  constructor
  · rintro ⟨r,h⟩ x y e
    apply (Information.mk_iff conversion).mp
    exact (h x).symm.trans ((congrArg r (Quotient.sound e)).trans (h y))
  · intro h
    exact ⟨Quotient.lift (fun x => typeCode (resultAt q x))
      (fun x y e => Quotient.sound (h x y e)),fun _ => rfl⟩

variable {F : Quotient conversion → Type}
/-- A dependent observer can return a value in the fibre indexed by
the conversion class of the instantiated result type. -/
def dependent (output : ∀ A : Expr, Expr → F (typeCode A)) (A t : Expr) :
    Sigma F := ⟨typeCode A,output A t⟩

def answer (output : ∀ A : Expr, Expr → F (typeCode A))
    (q : Test D g u) (z : Rep (dependent output) D g u) : Sigma F :=
  Information.readClass (see (dependent output) u) z q

theorem answer_eq (output : ∀ A : Expr, Expr → F (typeCode A))
    (q : Test D g u) (x : Input D g) :
    answer output q (encode (dependent output) u x) =
      ⟨typeCode (resultAt q x),output (resultAt q x) (valueAt q x)⟩ := rfl

theorem answer_pull (output : ∀ A : Expr, Expr → F (typeCode A))
    (a : Op D g u h v) (q : Test D h v) (z : Rep (dependent output) D g u) :
    answer output q (perform ok (dependent output) a z) =
    answer output (pull ok a q) z := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change dependent output (resultAt q (advance ok a x)) (valueAt q (advance ok a x)) =
      dependent output (resultAt (pull ok a q) x) (valueAt (pull ok a q) x)
    rw [(fusion ok a q x).1,(fusion ok a q x).2.1]

def tagged (A t : Expr) := (typeCode A,read A t)

/-- The least refinement that keeps both the old answers and the
instantiated result types up to conversion, for every admitted test. -/
theorem least_refinement {C : Type} (code : Input D g → C) (u : Uses) :
    Information.Keeps code (encode (tagged read) u) ↔
      Information.Keeps code (encode read u) ∧
      ∀ x y, code x = code y → ∀ q : Test D g u, Join (resultAt q x) (resultAt q y) := by
  simp only [Information.Keeps,encode,Information.minimal_iff,funext_iff,see,tagged,
    Prod.mk.injEq,typeCode,Information.mk_iff]
  change (∀ x y, code x = code y → ∀ q : Test D g u,
    Join (resultAt q x) (resultAt q y) ∧ _) ↔ _
  exact ⟨fun h => ⟨fun x y e q => (h x y e q).2,fun x y e q => (h x y e q).1⟩,
    fun h x y e q => ⟨h.2 x y e q,h.1 x y e q⟩⟩

namespace Example
-- A : Type 2, y : A. Reading y consumes it once and never reads A at run time.
def telescope : Ctx := [⟨.linear,.var 0⟩,⟨.index,.univ 2⟩]

theorem exactBill : Budget telescope (delta 0) := by
  rintro (_|(_|i)) b h
  · simp [telescope] at h; subst b; decide
  · simp [telescope] at h; subst b; decide
  · simp [telescope] at h

def query (closed : D.sig.holes = []) : Test D telescope (delta 0) where
  names := [.linear,.index]
  sub := .var
  body := .var 0
  result := .var 1
  bill := delta 0
  checked := by
    refine ⟨?_,.useVar (Nat.zero_lt_succ 1),?_⟩
    · have h : Types D.sig telescope (.var 0) (lift 1 (.var 0)) :=
        .var (b := ⟨.linear,.var 0⟩) rfl
      simpa [Scope.at_,place,lift,mapVars] using h
    · rintro (_|(_|i)) b h <;> simp [Scope.frame] at h <;> subst b <;> decide
  spent := by
    rw [place]
    exact .var (b := ⟨.linear,.var 0⟩) rfl
  budget := by simpa [frame,resources,flat,closed] using exactBill

def input {A y : Expr} (a : Types D.sig [] A (.univ 2)) (b : Types D.sig [] y A)
    (sa : Shown D [] A) (sb : Shown D [] y) : Input D telescope := by
  refine ⟨(fun i => if i = 0 then y else A),?_,.nil,?_,?_⟩
  · rintro (_|(_|i)) c e <;> simp [telescope] at e <;> subst c
    · simpa [lift,mapVars,runVar] using b
    · simpa [lift,mapVars,runUniv] using a
  · rintro (_|(_|i)) h <;> simp [marks,telescope] at h <;> cases h
  · rintro (_|(_|i)) h
    · exact sb
    · exact sa
    · simp [telescope] at h; omega

def blind (_ _ : Expr) := ()
theorem lost (closed : D.sig.holes = []) :
    ¬ ∃ r : Rep blind D telescope (delta 0) → Quotient conversion,
      ∀ x, r (encode blind (delta 0) x) = typeCode (resultAt (query closed) x) := by
  intro h
  let x : Input D telescope := input (A := .univ 1) (y := .univ 0) .univ .univ .univ .univ
  let y : Input D telescope := input (A := .pi .once .index (.univ 1) (.univ 1))
    (y := .lam .once .index (.univ 1) (.univ 0))
    (.pi (l := 2) (r := 2) .univ .univ) (.lam (l := 2) .univ .univ)
    (.pi (by intro e; cases e) .univ .univ) (.lam (by intro e; cases e) .univ .univ)
  have bad := (type_iff blind (query closed)).mp h x y rfl
  simp only [resultAt,query,place,runVar] at bad
  change Join (.univ 1) (.pi .once .index (.univ 1) (.univ 1)) at bad
  cases bad.unique (by simp [normal]) (by simp [normal])
end Example

#print axioms within_exact_iff
#print axioms spentExact
#print axioms charge_iff
#print axioms reuse_constant
#print axioms least_of_low
#print axioms reuse_gap
#print axioms finite_least_iff
#print axioms least_placement_iff
#print axioms moveChecked
#print axioms lift_comp
#print axioms lift_id
#print axioms argument
#print axioms closedArgument
#print axioms fusion
#print axioms typed
#print axioms perform_comp
#print axioms perform_id
#print axioms unique
#print axioms future_iff
#print axioms instantiate
#print axioms type_iff
#print axioms answer_pull
#print axioms least_refinement
#print axioms Example.lost

end Yuta.DependentObservation

