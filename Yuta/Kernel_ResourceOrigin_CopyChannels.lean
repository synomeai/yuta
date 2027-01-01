import Yuta.Kernel_Consumption
import Yuta.Kernel_StructuralOrigin_Transport
import Yuta.Kernel_ResourceOrigin_Six
import Yuta.Kernel_SlotCode

/-! Two meanings of copying in yuta.

Logical copying preserves the entire type contract. The runtime projection
below asks only about the visible part of that contract after erasing Sigma
fields. It is a structural test, not a heap permission or a proof that an
arbitrary native representation admits memcpy. Family share positions are
public obligations: the signature does not tell us which ones are erased.
The demand theorems below also work for two completely independent policies.
-/
namespace Yuta.CopyChannels
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Structural

inductive Channel where
  | logical | runtime
  deriving Repr, DecidableEq

open Channel

structure Parts where
  visible : Bool
  hidden : Bool
  deriving Repr, DecidableEq

def Parts.all (p : Parts) := p.visible && p.hidden

def Parts.both (p q : Parts) : Parts :=
  ⟨p.visible && q.visible, p.hidden && q.hidden⟩

def Parts.field (b : Grant) (p : Parts) : Parts :=
  if !b.consumes then ⟨true,true⟩
  else if b.live then p else ⟨true,p.all⟩

theorem both_all (p q : Parts) : (p.both q).all = (p.all && q.all) := by
  rcases p with ⟨_|_,_|_⟩ <;> rcases q with ⟨_|_,_|_⟩ <;> rfl

theorem field_all (b : Grant) (p : Parts) :
    (p.field b).all = (!b.consumes || p.all) := by
  unfold Parts.field
  cases b.consumes <;> cases b.live <;> simp [Parts.all]

/-- Split visible obligations from removed ones. Lambda and application
follow the kernel's type-producing expressions. The family case retains
the existing share policy at its abstraction boundary. -/
def scan (d : Yuta.Typing.Sig) (m : Mask) : Expr → Parts
  | .sigma b c a t =>
    ((scan d m a).field b).both ((scan d (under b m) t).field c)
  | .lam _ _ _ t => scan d (under .index m) t
  | .app f _ => scan d m f
  | t => ⟨copies d m t,true⟩

theorem recombine (d m t) : (scan d m t).all = copies d m t := by
  induction t using Expr.rec (motive_2 := fun _ => True) generalizing m with
  | sigma b c a t x y => rw [scan,both_all,field_all,field_all,x,y,copies]
  | lam _ _ _ _ _ ih => rw [scan,ih,copies]
  | app _ _ ih _ => rw [scan,ih,copies]
  | nil | cons => trivial
  | _ => simp [scan,Parts.all]

def check (c : Channel) (p : Parts) :=
  match c with
  | logical => p.all
  | runtime => p.visible

/-- Use a settled representative for both observations. No assumption of
normalization for ill-typed expressions. -/
def CopyableAt (c : Channel) (d : Yuta.Typing.Sig) (m : Mask) (a : Expr) :=
  ∃ t, Star a t ∧ Compute.settled t = true ∧ check c (scan d m t) = true

variable {d : Yuta.Typing.Sig} {m : Mask} {a t : Expr}

theorem compute (r : Star a t) (n : Compute.settled t = true) (c : Channel) :
    CopyableAt c d m a ↔ check c (scan d m t) = true := by
  constructor
  · rintro ⟨u,s,v,h⟩
    rwa [Compute.unique (r.join.symm.trans s.join) n v]
  · exact fun h => ⟨_,r,n,h⟩

/-- The logical channel is precisely the former settled copy test.
This equality does not assume that the input normalizes. -/
theorem logical_iff : CopyableAt logical d m a ↔
    ∃ t, Star a t ∧ Compute.settled t = true ∧ copies d m t = true := by
  simp only [CopyableAt,check,recombine]

theorem logical_forget : CopyableAt logical d m a → Copyable d m a :=
  fun h => (logical_iff.mp h).elim fun t w => ⟨t,w.1,w.2.2⟩

theorem logical_exact (r : Star a t) (n : Compute.settled t = true) :
    CopyableAt logical d m a ↔ Yuta.Admission.Copyable d m a := by
  rw [compute r n,← exactCopy,Structural.normal r n,exactEdges]
  simp only [check,recombine]

theorem visible_of_logical : CopyableAt logical d m a → CopyableAt runtime d m a := by
  rintro ⟨t,r,n,h⟩
  exact ⟨t,r,n,(Bool.and_eq_true_iff.mp h).1⟩

theorem recover (r : Star a t) (n : Compute.settled t = true) :
    CopyableAt logical d m a ↔ CopyableAt runtime d m a ∧ (scan d m t).hidden = true := by
  rw [compute r n,compute r n]
  exact Bool.and_eq_true_iff

def infer (d : Yuta.Typing.Sig) (m : Mask) (t : Expr) (h : SN t) : Parts :=
  scan d m (Yuta.Decision.Total.nf t h)

theorem infer_spec (h : SN a) (c : Channel) :
    CopyableAt c d m a ↔ check c (infer d m a h) = true :=
  compute (Yuta.Decision.Total.reaches h).1 (Yuta.Decision.Total.reaches h).2 c

theorem kernel (h : SN a) :
    CopyableAt logical d m a ↔ Yuta.Admission.Copyable d m a :=
  logical_exact (Yuta.Decision.Total.reaches h).1 (Yuta.Decision.Total.reaches h).2

theorem typed (ok : Yuta.Typing.Declared d) {g : Ctx} (w : Yuta.Typing.Formed d g)
    (j : Yuta.Typing.Types d g a t) :
    CopyableAt logical d m a ↔ Yuta.Admission.Copyable d m a :=
  kernel (Yuta.Typing.strong ok w j)

theorem logical_sub {s : Yuta.Metatheory.Sub} {n : Mask} (h : CopyableAt logical d m a)
    (p : Pull d m n s) (sn : SN (run s a)) :
    CopyableAt logical d n (run s a) :=
  (kernel sn).mpr ((logical_forget h).sub (transfer.mp p))

/-! The next results are independent of the structural interpretation.
A requirement concerns repeated use, not discard, which remains separate. -/
open Origin (mixed top e g casesD)
abbrev Policy := Channel → Prop

def requires (P : Policy) (u : D) :=
  (u.get 0 = .many → P logical) ∧ (u.get 1 = .many → P runtime)

def strongest (P : Policy) (u : D) :=
  if u.get 1 = .many then P runtime
  else (u.get 0 = .many → P logical)

/-- Checking just the most visible repeated channel is exact precisely
when runtime permission already includes logical permission. -/
theorem shortcut (P : Policy) :
    (∀ u, strongest P u ↔ requires P u) ↔ (P runtime → P logical) := by
  constructor
  · exact fun h r => ((h top).mp r).1 rfl
  · intro h u
    unfold strongest requires
    split
    · rename_i r
      exact ⟨fun x => ⟨fun _ => h x, fun _ => x⟩,fun x => x.2 r⟩
    · rename_i r; simp [r]

private theorem mul_many (x y : Q) (h : x * y = .many) : x = .many ∨ y = .many := by
  cases x <;> cases y <;> revert h <;> decide

theorem compose {P : Policy} {x y : D} (l : requires P x) (r : requires P y) :
    requires P (x * y) :=
  ⟨fun h => (mul_many (x.get 0) (y.get 0) h).elim l.1 r.1,
   fun h => (mul_many (x.get 1) (y.get 1) h).elim l.2 r.2⟩

theorem safeErase (P : Policy) (u : D) (v : requires P u) : requires P (e * u) :=
  compose (by simp [requires,Origin.e,pair]) v

theorem erase_iff (P : Policy) :
    (∀ u, strongest P u → strongest P (e * u)) ↔ (P runtime → P logical) := by
  constructor
  · exact fun h r => h top r rfl
  · intro h u
    rw [(shortcut P).mpr h,(shortcut P).mpr h]
    exact safeErase P u

theorem repeated (P : Policy) :
    (requires P g ↔ P logical) ∧ (requires P mixed ↔ P logical) ∧
    (requires P top ↔ P logical ∧ P runtime) := by
  simp [requires,Origin.g,Origin.mixed,Origin.top,pair]

def structuralPolicy (d : Yuta.Typing.Sig) (m : Mask) (a : Expr) : Policy :=
  fun c => CopyableAt c d m a

theorem collapse (u : D) :
    requires (structuralPolicy d m a) u ↔ (u.get 0 = .many → CopyableAt logical d m a) :=
  ⟨fun h => h.1,fun h => ⟨h,fun r => visible_of_logical (h (runtimeMany r))⟩⟩

/-- A mixed bill repeats logical use but transfers the value only once.
For a normalizing type this demands exactly the kernel's copy evidence. -/
theorem mixed_iff (h : SN a) :
    requires (structuralPolicy d m a) mixed ↔ Copyable d m a :=
  (repeated _).2.1.trans (kernel h)

/-- Matches the current parameter obligation on all seven grants. -/
theorem asks (h : SN a) (b : Grant) (ctx : Ctx) :
    requires (structuralPolicy d (marks ctx) a) b.weight ↔
      Asks d ctx ⟨b,a⟩ := by
  rw [collapse,kernel h]
  unfold Asks
  rw [Origin.repeatable,← open_iff,openMode]

/-! Closed, inhabited counterexample. The left function may be called once,
the right one many times. Only the right one occurs in the emitted pair. -/
namespace Example
open Surface.Machine
def F : Fams := { sig := {} }
def funTy (k : Calls) := Expr.pi k .linear (.univ 1) (.univ 1)
def ident (k : Calls) := Expr.lam k .linear (.univ 1) (.var 0)
def box (k : Calls) := Expr.sigma .erased .linear (funTy k) (funTy .many)
def value (k : Calls) := Expr.pack (box k) (ident k) (ident .many)

theorem identityTyped (k : Calls) :
    Yuta.Typing.Types F.sig [] (ident k) (funTy k) := by
  refine .lam (l := 2) .univ ?_
  have j := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := F.sig) (g := [⟨.linear,.univ 1⟩])
    (i := 0) (b := ⟨.linear,.univ 1⟩) rfl
  simpa [lift,mapVars] using j

theorem identityPaid (k : Calls) : Admit F {} true (ident k) (tail (delta 0)) := by
  refine .useLam (fun h => by cases h) .useUniv (.useVar (by decide)) (fun _ => ⟨by decide,?_⟩)
  intro _ i b h
  simp [Scope.frame] at h

theorem accepted (k : Calls) : TermOK F {} (value k) (box k) Yuta.Metatheory.zero := by
  have closed : plus (times Grant.erased.weight (tail (delta 0))) (times Grant.linear.weight (tail (delta 0))) =
      Yuta.Metatheory.zero := by
    funext i
    simp [plus,times,tail,delta,Yuta.Metatheory.zero,Rig.mc _ (0 : D),Rig.zm,Rig.za]
  rw [← closed]
  have ty (s : Scope) (c : Calls) : Admit F s false (funTy c) Yuta.Metatheory.zero :=
    .usePi (fun h => by cases h) .useUniv .useUniv
  refine ⟨?_,?_,?_⟩
  · simp only [Scope.at_,value,box,ident,funTy,place,up]
    refine .pack (a := funTy k) (e := funTy .many) (b := .erased) (c := .linear)
      (.sigma (l := 2) (r := 2) (.pi (l := 2) (r := 2) .univ .univ)
        (.pi (l := 2) (r := 2) .univ .univ)) (.refl _) (.cons ?_ (.cons ?_ .nil))
    · simpa [Yuta.Term.subst,mapVars,funTy,ident] using identityTyped k
    · simpa [Yuta.Term.subst,mapVars,funTy,ident] using identityTyped .many
  · refine .usePack (s := box k) (l := funTy k) (r := funTy .many) (b := .erased) (c := .linear) ?_
      (.useSigma (fun h => by cases h) (fun h => by cases h) (ty _ _) (ty _ _))
      (identityPaid k) (identityPaid .many) (fun h => by cases h) (fun h => by cases h)
    simp only [box,funTy]; exact .refl _
  · exact Yuta.Typing.Budget.nil

def output : Code := .pair false true .absent (.fn (.slot 0))
theorem emitted (k : Calls) : Emits F.sig {} [] (value k) output := by
  exact Generates.pack (a := box k) (x := ident k) (y := ident .many)
    (b := .erased) (c := .linear) (A := funTy k) (B := funTy .many)
    (by simp [box,funTy]; exact .refl _) (.lam .slot) (.lam .slot)

theorem runs : evalAt 5 [] output = .ok (.pair false true .absent (.fn [] (.slot 0))) := by
  simp [output,evalAt,evalWith,Code.layer,Yuta.Term.Eval.binary]
  rfl

theorem settled (k : Calls) : Compute.settled (box k) = true := by
  simp [box,funTy,Compute.settled]

abbrev P (k : Calls) := structuralPolicy F.sig (marks []) (box k)

/-- The erased function is the only possible obstacle, independently of the masks. -/
theorem boxChannels (d : Yuta.Typing.Sig) (m n : Mask) (k : Calls) :
    CopyableAt runtime d m (box k) ∧ (CopyableAt logical d n (box k) ↔ k = .many) := by
  rw [compute .refl (settled k),compute .refl (settled k)]
  rcases k.eq_once_or_many with rfl|rfl <;>
    simp [check,box,scan,funTy,copies,Parts.both,Parts.field,Parts.all,Grant.live,Grant.consumes,Grant.linear,Grant.erased]

theorem strict : P .once runtime ∧ ¬ P .once logical :=
  let h := boxChannels F.sig (marks []) (marks []) .once
  ⟨h.1,fun a => absurd (h.2.mp a) (by decide)⟩

theorem full : P .many logical := (boxChannels F.sig (marks []) (marks []) .many).2.mpr rfl

theorem noDecoder : ¬ ∃ read : Code → Prop, ∀ k c,
    Emits F.sig {} [] (value k) c → (read c ↔ P k logical) := by
  rintro ⟨read,h⟩
  exact strict.2 ((h .once _ (emitted .once)).mp ((h .many _ (emitted .many)).mpr full))

theorem runtimeInsufficient : P .once runtime ∧ ¬ requires (P .once) mixed :=
  ⟨strict.1,fun h => strict.2 ((repeated _).2.1.mp h)⟩

theorem badShortcut : strongest (P .once) top ∧ ¬ strongest (P .once) (e * top) :=
  ⟨strict.1, fun h => strict.2 (h rfl)⟩

-- A projection-local substitution need not discharge a public family
-- requirement. This is a raw signature example, not a DataOK declaration.
def publicSig : Yuta.Typing.Sig :=
  { fams := [⟨"Wrap",1,some [0],⟨[.univ 2],[]⟩⟩] }
def wrap (a : Expr) := Expr.fam "Wrap" [a]
def replaceBox : Yuta.Metatheory.Sub := fun _ => box .once

theorem publicBoundary :
    CopyableAt runtime publicSig (fun _ => true) (wrap (.var 0)) ∧
    CopyableAt runtime publicSig (marks []) (replaceBox 0) ∧
    ¬ CopyableAt runtime publicSig (marks []) (run replaceBox (wrap (.var 0))) := by
  have r : run replaceBox (wrap (.var 0)) = wrap (box .once) := by
    simp [wrap,replaceBox]
  rw [r,show replaceBox 0 = box .once from rfl,compute .refl (by simp [wrap,Compute.settled]),
    compute .refl (settled .once),compute .refl (by simp [wrap,box,funTy,Compute.settled])]
  have f : (publicSig.find "Wrap").bind Yuta.Typing.Decl.share = some [0] := by rfl
  simp [check,wrap,scan,copies,f,box,funTy,Parts.both,Parts.field,Grant.live,Grant.consumes,Grant.linear,Grant.erased]

end Example

/-! If an interface gives *different* facts for a type variable in each
channel, logical-to-visible is conditional too. -/
def withFacts (d : Yuta.Typing.Sig) (facts : Channel → Mask) (a : Expr) : Policy :=
  fun c => CopyableAt c d (facts c) a

theorem atVar (d : Yuta.Typing.Sig) (ms : Channel → Mask) (i : Nat) (c : Channel) :
    withFacts d ms (.var i) c ↔ ms c i = true := by
  unfold withFacts
  rw [compute .refl (by simp [Compute.settled])]
  cases c <;> simp [scan,check,copies,Parts.all]

theorem independent (d : Yuta.Typing.Sig) (l r : Bool) :
    ∃ ms : Channel → Mask,
      (withFacts d ms (.var 0) logical ↔ l = true) ∧
      (withFacts d ms (.var 0) runtime ↔ r = true) := by
  refine ⟨fun c _ => match c with | logical => l | runtime => r, ?_⟩
  rw [atVar,atVar]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem forward_iff (d : Yuta.Typing.Sig) (ms : Channel → Mask) :
    (∀ a, withFacts d ms a logical → withFacts d ms a runtime) ↔
    (∀ i, ms logical i = true → ms runtime i = true) := by
  constructor
  · intro p i h
    exact (atVar ..).mp (p (.var i) ((atVar ..).mpr h))
  · rintro sub a ⟨u,r,n,v⟩
    apply visible_of_logical
    rw [logical_exact r n]
    apply Yuta.Admission.Copyable.more (d := d) (fun _ _ h => h) sub
    exact (logical_exact r n).mp ⟨u,r,n,v⟩

theorem reverse_fails (d : Yuta.Typing.Sig) (ms : Channel → Mask) :
    ∃ a, withFacts d ms a runtime ∧ ¬ withFacts d ms a logical := by
  have h := Example.boxChannels d (ms runtime) (ms logical) .once
  exact ⟨Example.box .once,h.1,fun a => absurd (h.2.mp a) (by decide)⟩

/-- Two complete typed uses must preserve both source obligations and
the projected representation. -/
theorem handoff (P : Policy) :
    (∃ u : D, u.get 1 = .many ∧ requires P u) ↔ P logical ∧ P runtime := by
  constructor
  · rintro ⟨u,h,p⟩
    exact ⟨p.1 (runtimeMany h),p.2 h⟩
  · exact fun h => ⟨top,rfl,(repeated P).2.2.mpr h⟩

theorem pathSub {P : Policy} {x y : Origin.Paths}
    (l : requires P (Origin.measure x)) (r : requires P (Origin.measure y)) :
    requires P (Origin.measure (Origin.plug x y)) := by
  rw [Origin.plugD]; exact compose l r

private theorem add_many (x y : Q) :
    x + y = .many ↔ x = .many ∨ y = .many ∨ (x ≠ 0 ∧ y ≠ 0) := by
  cases x <;> cases y <;> decide

/-- When two sources are identified, the extra condition is exactly
overlap in the corresponding channel. -/
theorem alias (P : Policy) (x y : D) :
    requires P (x+y) ↔ requires P x ∧ requires P y ∧
      (x.get 0 ≠ 0 → y.get 0 ≠ 0 → P logical) ∧
      (x.get 1 ≠ 0 → y.get 1 ≠ 0 → P runtime) := by
  change ((x.get 0 + y.get 0 = .many → _) ∧ (x.get 1 + y.get 1 = .many → _)) ↔ _
  rw [add_many,add_many]
  unfold requires
  grind

#guard scan Example.F.sig (marks []) (Example.box .once) == ⟨true,false⟩
#guard scan Example.F.sig (marks []) (Example.box .many) == ⟨true,true⟩
#guard scan Example.F.sig (marks []) (Example.funTy .once) == ⟨false,true⟩
#guard scan Example.F.sig (marks []) (.sigma .linear .erased
  (Example.funTy .once) (Example.funTy .once)) == ⟨false,false⟩

end Yuta.CopyChannels
