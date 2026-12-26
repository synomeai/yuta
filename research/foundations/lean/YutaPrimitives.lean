import K10.Buffer
import K10.Completion
import K10.Zero.Rescan
import Tests.ZeroBoundaries
import K10.StorageProviders
import Foundations.Behavior

namespace Yuta.Primitives
open K1 K10 K10.Z K10.UseTree
set_option maxHeartbeats 2000000

def E : D := pair 1 0 (by decide)
def G : D := pair .many 0 (by decide)
def M : D := pair .many 1 (by decide)
def R : D := pair .many .many (by decide)
def collapse (d : D) : D :=
  if d.get 0 = .many ∧ d.get 1 = 1 then R else d
def Same (a b : D) := collapse a = collapse b
def fingerprint (a : D) :=
  (accepts .index a, accepts (.pass .erased) a, accepts (.pass .linear) a,
   accepts (.pass .ghostReuse) a, accepts (.pass .reuse) a)

theorem fields {x y : D} (e : (x.get 0,x.get 1) = (y.get 0,y.get 1)) : x = y := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

theorem casesD (d : D) : d = 0 ∨ d = E ∨ d = 1 ∨ d = G ∨ d = M ∨ d = R := by
  have h := six d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h
  · exact .inl (fields h)
  · exact .inr (.inl (fields h))
  · exact .inr (.inr (.inl (fields h)))
  · exact .inr (.inr (.inr (.inl (fields h))))
  · exact .inr (.inr (.inr (.inr (.inl (fields h)))))
  · exact .inr (.inr (.inr (.inr (.inr (fields h)))))

theorem profile (a b : D) : Same a b ↔ fingerprint a = fingerprint b := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨fun _ => rfl,fun _ => rfl⟩ |
      exact ⟨fun h => by have z := congrArg (fun d : D => (d.get 0,d.get 1)) h; contradiction,
        fun h => by contradiction⟩

theorem test (a b : D) (h : Same a b) (m : Mode) : accepts m a = accepts m b := by
  have f := (profile a b).mp h
  simp only [fingerprint,Prod.mk.injEq] at f
  cases m with
  | index | copied => exact f.1
  | pass m => cases m <;> simp_all

theorem arithmetic (a b : D) :
    collapse (a+b) = collapse (collapse a + collapse b) ∧
    collapse (a*b) = collapse (collapse a * collapse b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> apply fields <;> rfl

theorem channels (a : D) : (collapse a).get 0 = a.get 0 ∧
    ((collapse a).get 1 = 0 ↔ a.get 1 = 0) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem lost : Same M R ∧ M.get 1 ≠ R.get 1 := ⟨rfl,by decide⟩

theorem plus {a b c d : D} (h : Same a b) (k : Same c d) : Same (a+c) (b+d) := by
  unfold Same at *
  rw [(arithmetic a c).1,(arithmetic b d).1,h,k]
theorem times {a b c d : D} (h : Same a b) (k : Same c d) : Same (a*c) (b*d) := by
  unfold Same at *
  rw [(arithmetic a c).2,(arithmetic b d).2,h,k]

theorem summed {n : Nat} (v w : Vec D n) (h : ∀ i, Same (v i) (w i)) :
    Same (total v) (total w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact plus (h 0) (ih (fun i => v i.succ) (fun i => w i.succ) (fun i => h i.succ))

theorem matrixTest {n m : Nat} (A B : Mat D m n) (x y : Vec D n)
    (eq : ∀ j i, Same (A j i) (B j i)) (v : ∀ i, Same (x i) (y i)) (j : Fin m) :
    Same (act A x j) (act B y j) := by
  unfold act
  apply summed
  intro i
  exact times (eq j i) (v i)
end Yuta.Primitives

namespace Yuta.Primitives
open K1 K10 K10.Z K10.UseTree K10.Z.Transport
variable {n m : Nat}
def bits (b : Mode) := (accepts b 0,accepts b E,accepts b 1)
theorem recoverMode (a b : Mode) : bits a = bits b → a = b := by
  cases a <;> cases b <;> repeat' first | rfl | (intro h; contradiction) | (rename_i u; cases u)
  all_goals intro; rfl

theorem legalTests (g : Env n) (v : Mixed.Demand n) :
    legal g v ↔ ∀ i, accepts (g i) (v i) = true := by
  have localEq (b : Mode) (d : D) : accepts b d = true ↔
      ∀ c, rank ((low b).get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank ((weight b).get c) := by
    cases b with
    | pass b => exact decide_eq_true_iff
    | index | copied => rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨fun h i => (localEq ..).mpr (fun c => ⟨h.1 i c,h.2 i c⟩),
    fun h => ⟨fun i c => ((localEq ..).mp (h i) c).1,fun i c => ((localEq ..).mp (h i) c).2⟩⟩

theorem verifyInvariant (g : Env n) (h : Env m) (A B : Mat D m n)
    (eq : ∀ j i, Same (A j i) (B j i)) :
    verify g h A = true ↔ verify g h B = true := by
  rw [verify_exact,verify_exact]
  have keep (d : Mixed.Demand n) : legal h (act A d) ↔ legal h (act B d) := by
    rw [legalTests,legalTests]
    exact forall_congr' fun j => by rw [test _ _ (matrixTest A B d d eq (fun _ => rfl) j) (h j)]
  exact ⟨fun x d ok => (keep d).mp (x d ok),fun x d ok => (keep d).mpr (x d ok)⟩

theorem rescanTest {g : Ctx n} {h : Ctx m} {s : Sub n m} {A B : Mat D m n}
    {t : Term n} {a : Term m} {x q}
    (original : scan g t = some (x,q)) (typed : Conv.Maps g h s)
    (upper : Rescan.Upper g h A) (images : Rescan.Columns h s A x)
    (targetType : inferWith norm h (sub s t) = some a)
    (eq : ∀ j i, Same (A j i) (B j i)) :
    ∃ y r, scan h (sub s t) = some (y,r) ∧
      ∀ j b, accepts b (demand y j) = accepts b (act B (demand x) j) := by
  obtain ⟨y,r,sc,e⟩ := Rescan.exactDemand original typed upper images targetType
  refine ⟨y,r,sc,fun j b => ?_⟩
  rw [e]
  exact test _ _ (matrixTest A B _ _ eq (fun _ => rfl) j) b

open K10.Z.Boundaries
-- Exercise the actual checker on two bodies that realize the lost distinction.
def aliasBody (b : Mode) : Term 1 := .pack (K10.Z.Boundaries.fields b lin) (.var 0) (.var 0)
def demandOf (b : Mode) := (scan (env1 shared) (aliasBody b)).map fun p =>
    ((demand p.1 0).get 0,(demand p.1 0).get 1)
#guard (check (duplicate shared gone lin false)).isSome
#guard (check (duplicate shared lin lin false)).isSome
#guard decide (demandOf gone = some (.many,1))
#guard decide (demandOf lin = some (.many,.many))
#guard changedResult
#guard (executable (link idx byOtherType onlyType)).isSome
set_option maxRecDepth 8192 in
theorem emittedSame : (executable (link idx byOtherType onlyType)) = (executable (link idx byOtherType valueFamily)) := by rfl
end Yuta.Primitives

namespace Yuta.Primitives.Storage
open K10 K10.Retry K10.Storage

abbrev Action := Request × Bool
def fire (d : Device) (s : d.State) (a : Action) := d.step s a.1 a.2
def runD (d : Device) (s : d.State) (t : List Action) := t.foldl (fire d) s
def replay (xs : Records) (t : List Action) := runD Forward.device xs t

-- The contract determines arbitrary mixed requests, not only a fixed request.
theorem trace (d : Device) (law : Contract d) (s : d.State) (t : List Action) :
    d.read (runD d s t) = replay (d.read s) t := by
  induction t generalizing s with
  | nil => rfl
  | cons a t ih =>
    change d.read (runD d (fire d s a) t) = replay (fire Forward.device (d.read s) a) t
    rw [ih]
    rcases a with ⟨x,b⟩
    cases b <;> simp [fire,Forward.device,law.append,law.refused] <;> rfl

def Public (d : Device) :=
  ∀ xs t, d.read (runD d (d.load xs) t) = replay xs t

theorem publicOK {d : Device} (h : Contract d) : Public d := by
  intro xs t
  rw [trace d h,h.initial]

-- Experimental reconstruction of the *reachable* part of the contract.
def Reach (d : Device) (s : d.State) := ∃ xs t, runD d (d.load xs) t = s
def ReachLaw (d : Device) :=
  (∀ xs, d.read (d.load xs) = xs) ∧
  ∀ s, Reach d s → ∀ a, d.read (fire d s a) = fire Forward.device (d.read s) a

theorem concatD (d : Device) (s : d.State) (t u : List Action) :
    runD d s (t ++ u) = runD d (runD d s t) u := List.foldl_append
theorem concatR (xs : Records) (t u : List Action) :
    replay xs (t ++ u) = replay (replay xs t) u := concatD Forward.device xs t u

theorem publicExact (d : Device) : Public d ↔ ReachLaw d := by
  constructor
  · intro h
    refine ⟨fun xs => h xs [],?_⟩
    rintro _ ⟨xs,t,rfl⟩ a
    rw [h xs t]
    have v := h xs (t ++ [a])
    rw [concatD,concatR] at v
    exact v
  · rintro ⟨init,step⟩ xs t
    suffices aux : ∀ s, Reach d s → d.read (runD d s t) = replay (d.read s) t by
      rw [aux (d.load xs) ⟨xs,[],rfl⟩,init]
    induction t with
    | nil => exact fun _ _ => rfl
    | cons a t ih =>
      intro s rs
      have r : Reach d (fire d s a) := by
        obtain ⟨ys,u,rfl⟩ := rs
        exact ⟨ys,u++[a],by simp [runD,List.foldl_append]⟩
      change d.read (runD d (fire d s a) t) = replay (fire Forward.device (d.read s) a) t
      rw [ih _ r,step _ rs]

-- A hidden test mode that cannot be reached through load and step.
def hidden : Device where
  State := Bool × Records
  load xs := (false,xs)
  read s := s.2
  step s x ok := if s.1 then (true,[]) else (false,if ok then s.2 ++ [x] else s.2)

theorem hiddenPublic : Public hidden := by
  intro xs t
  induction t generalizing xs with
  | nil => rfl
  | cons a t ih => exact ih (fire Forward.device xs a)

theorem hiddenFails : ¬ Contract hidden := by
  intro law
  have x := law.refused (true,prior) ⟨0,0⟩
  contradiction

theorem unidentifiable :
    ¬ ∃ P : (Records → List Action → Records) → Prop,
      ∀ d : Device, P (fun xs t => d.read (runD d (d.load xs) t)) ↔ Contract d := by
  rintro ⟨P,e⟩
  have h := (e Forward.device).mpr Forward.correct
  have eq : (fun xs t => hidden.read (runD hidden (hidden.load xs) t)) =
      (fun xs t => Forward.device.read (runD Forward.device (Forward.device.load xs) t)) :=
    funext fun xs => funext fun t => hiddenPublic xs t
  exact hiddenFails ((e hidden).mp (eq.symm ▸ h))

-- The precise extra condition when a migration injects states.
theorem fromRead (d : Device) (h : Public d) (s : d.State) (rs : Reach d s)
    (t : List Action) : d.read (runD d s t) = replay (d.read s) t := by
  obtain ⟨xs,u,rfl⟩ := rs
  rw [h xs u]
  have v := h xs (u ++ t)
  rw [concatD,concatR] at v
  exact v

theorem moveExact (d : Device) (s : d.State) (xs : Records) :
    (∀ t, d.read (runD d s t) = replay xs t) ↔
    (d.read s = xs ∧ ∀ t, d.read (runD d s t) = replay (d.read s) t) :=
  ⟨fun h => ⟨h [],by rw [show d.read s = xs from h []]; exact h⟩,
    fun ⟨e,h⟩ => by rw [← e]; exact h⟩

def inject (xs : Records) : hidden.State := (true,xs)
theorem readPreserved (xs : Records) : hidden.read (inject xs) = xs := rfl
theorem afterMove :
    hidden.read (runD hidden (inject prior) [(⟨0,0⟩,false)]) ≠
      replay prior [(⟨0,0⟩,false)] := by intro h; contradiction
end Yuta.Primitives.Storage

namespace Yuta.Primitives.Register
open K10 K10.Storage K10.Storage.Completion

-- Every certified transfer to one of the two current destinations has the
-- same extensional function. This uses a feature absent from Contract.
theorem readInjective (s : Store) : Function.Injective s.value.device.read := by
  cases s with
  | forward => exact fun _ _ e => e
  | reverse =>
    intro x y h
    change Reverse.Stack at x y
    change x.newestFirst.reverse = y.newestFirst.reverse at h
    have eq := congrArg List.reverse h
    cases x; cases y
    simp_all <;> rfl

theorem sameMove {a : Device} (b : Store)
    (x y : Transfer a b.value.device) : x.move = y.move := by
  funext s
  apply readInjective b
  exact (x.preserves s).trans (y.preserves s).symm

theorem copyDirect : (copy forward reverse).move = direct.move :=
  sameMove (a := Forward.device) .reverse (copy forward reverse) direct

theorem choices : (choose .forward .reverse [.copy,.direct] .auto).toOption = none ∧
    (choose .forward .reverse [.copy] .auto).toOption.isSome = true ∧
    (choose .forward .reverse [.direct] .auto).toOption.isSome = true := ⟨rfl,rfl,rfl⟩

-- Admission cannot be a predicate of the transfer function alone.
def admitted (o : Offer .forward .reverse) : Prop :=
  match o.proof with | .proven _ => True | _ => False

theorem noEvidenceFromMove :
    ¬ ∃ f : (Forward.device.State → Reverse.device.State) → Prop,
      ∀ o : Offer .forward .reverse, f o.move ↔ admitted o := by
  rintro ⟨f,h⟩
  have yes := (h (certified (copy forward reverse))).mpr trivial
  exact (h ⟨(copy forward reverse).move,.missing⟩).mp yes

-- Verified devices can record extra private state without changing reads.
def tagged : Device where
  State := Records × Bool
  read := Prod.fst
  load xs := (xs,false)
  step s x ok := (if ok then s.1 ++ [x] else s.1, s.2)
theorem taggedLaw : Contract tagged := ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
def tagMove (b : Bool) : Transfer Forward.device tagged :=
  ⟨fun s => (s,b),fun _ => rfl⟩
theorem privateDifference : (tagMove true).move ≠ (tagMove false).move := by
  intro h
  exact Bool.noConfusion (congrArg Prod.snd (congrFun h []))

end Yuta.Primitives.Register

namespace Yuta.Primitives.Core
variable {X S T I J : Type}

-- Relative identifiability. X ranges over possible full models, not just traces.
def recoverable (base : X → S) (answer : X → T) :=
  ∃ f : {s : S // ∃ x, base x = s} → T, ∀ x, f ⟨base x,x,rfl⟩ = answer x
theorem criterion (base : X → S) (answer : X → T) :
    recoverable base answer ↔ ∀ x y, base x = base y → answer x = answer y := by
  constructor
  · rintro ⟨f,t⟩ x y h
    rw [← t x,← t y]
    exact congrArg f (Subtype.ext h)
  · intro c
    exact ⟨fun s => answer (Classical.choose s.property),
      fun x => c _ x (Classical.choose_spec (show ∃ y, base y = base x from ⟨x,rfl⟩))⟩

-- One observation on finite words. Right contexts classify states.
-- Two-sided contexts classify independently replaceable fragments.
def stateEq (o : List I → T) (u v : List I) :=
  ∀ r, o (u ++ r) = o (v ++ r)
def fragEq (o : List I → T) (u v : List I) :=
  ∀ l r, o (l ++ u ++ r) = o (l ++ v ++ r)

theorem fragments (o : List I → T) (u v : List I) :
    fragEq o u v ↔ ∀ h, stateEq o (h ++ u) (h ++ v) := Iff.rfl

theorem splice {o : List I → T} {u v x y : List I}
    (a : fragEq o u v) (b : fragEq o x y) : fragEq o (u++x) (v++y) := by
  intro l r
  simpa only [List.append_assoc] using Eq.trans
    (show o (l ++ u ++ (x ++ r)) = o (l ++ v ++ (x ++ r)) from a l (x++r))
    (by simpa only [List.append_assoc] using b (l++v) r :
      o (l ++ v ++ (x ++ r)) = o (l ++ v ++ (y ++ r)))

theorem largest (o : List I → T) (R : List I → List I → Prop)
    (pres : ∀ u v, R u v → o u = o v)
    (plug : ∀ u v, R u v → ∀ l r, R (l++u++r) (l++v++r))
    (u v : List I) (h : R u v) : fragEq o u v :=
  fun l r => pres _ _ (plug u v h l r)

-- Use a third command to make the hidden difference observable.
inductive Cmd | set | clear | skip
def execute (s : Bool) : Cmd → Bool
  | .set => true | .clear => false | .skip => s
def bit (w : List Cmd) := w.foldl execute false
theorem stateNotFragment :
    stateEq bit [.clear] [.skip] ∧ ¬fragEq bit [.clear] [.skip] :=
  ⟨fun _ => rfl,fun h => Bool.noConfusion (h [.set] [])⟩

-- Closure of a desired set under all available positive tests.
def close (p : X → I → Prop) (a : X → Prop) (x : X) :=
  ∀ i, (∀ y, a y → p y i) → p x i
def definable (p : X → I → Prop) (a : X → Prop) :=
  ∃ t : I → Prop, ∀ x, a x ↔ ∀ i, t i → p x i
theorem positive (p : X → I → Prop) (a : X → Prop) :
    definable p a ↔ ∀ x, close p a x → a x := by
  constructor
  · rintro ⟨t,h⟩ x c
    exact (h x).mpr fun i e => c i (fun y hy => (h y).mp hy i e)
  · intro h
    exact ⟨fun i => ∀ y, a y → p y i,fun x => ⟨fun hx _ hi => hi x hx,h x⟩⟩

theorem idempotent (p : X → I → Prop) (a : X → Prop) (x : X) :
    close p (close p a) x ↔ close p a x :=
  ⟨fun c i h => c i (fun _ y => y i h),fun c _ h => h x c⟩

theorem separation (p : X → I → Prop) (a : X → Prop) :
    definable p a ↔ ∀ x, ¬a x → ∃ i, (∀ y, a y → p y i) ∧ ¬p x i := by
  rw [positive]
  constructor
  · intro h x n
    apply Classical.byContradiction
    intro bad
    exact n (h x fun i e => Classical.byContradiction (fun b => bad ⟨i,e,b⟩))
  · intro h x c
    apply Classical.byContradiction
    intro n
    obtain ⟨i,e,b⟩ := h x n
    exact b (c i e)

-- A preassigned two-element sequential category has one object and
-- two endomorphisms. The one possible object cannot be terminal.
theorem noTerminal : ¬ ∃ u : Bool, ∀ f : Bool, f = u :=
  fun ⟨_,h⟩ => Bool.noConfusion ((h true).trans (h false).symm)

-- On the same discrete two-object category, XOR and OR are strict
-- symmetric products with the same unit but disagree about copying.
def tensorLaws (f : Bool → Bool → Bool) :=
  (∀ x, f false x = x) ∧ (∀ x y, f x y = f y x) ∧
  (∀ x y z, f (f x y) z = f x (f y z))
theorem tensorDifference :
    tensorLaws Bool.xor ∧ tensorLaws Bool.or ∧
    Bool.xor true true ≠ true ∧ Bool.or true true = true := by
  unfold tensorLaws
  decide
end Yuta.Primitives.Core

namespace Yuta.Primitives.Syntax
-- No syntax assumed. A context and its substitution category are supplied.
structure Cat (B : Type) where
  Hom : B → B → Type
  id : ∀ X, Hom X X
  then' : {X Y Z : B} → Hom X Y → Hom Y Z → Hom X Z
  left : ∀ {X Y} (a : Hom X Y), then' (id X) a = a
  right : ∀ {X Y} (a : Hom X Y), then' a (id Y) = a
  assoc : ∀ {X Y Z W} (a : Hom X Y) (b : Hom Y Z) (c : Hom Z W),
    then' (then' a b) c = then' a (then' b c)

namespace Cat
variable {B : Type} (C : Cat B) {G E D F L : B}
-- A chosen family is represented by a projection p : E -> G.
def Over (p : C.Hom E G) (s : C.Hom D G) :=
  {a : C.Hom D E // C.then' a p = s}
def change {p : C.Hom E G} {s : C.Hom D G} (a : C.Over p s) (f : C.Hom F D) :
    C.Over p (C.then' f s) :=
  ⟨C.then' f a.val,by rw [C.assoc,a.property]⟩

theorem genericVar {p : C.Hom E G} {s : C.Hom D G} (a : C.Over p s) :
    (C.change (s := p) (p := p) ⟨C.id E,C.left p⟩ a.val).val = a.val :=
  C.right _

theorem substitution {p : C.Hom E G} {s : C.Hom D G} (a : C.Over p s)
    (f : C.Hom F D) (g : C.Hom L F) :
    (C.change (C.change a f) g).val = (C.change a (C.then' g f)).val :=
  (C.assoc g f a.val).symm

-- A uniform interpretation over every incoming context is already
-- determined by its value on identity. Naturality is essential.
theorem sectionAtId {p : C.Hom E G} (a : ∀ D (s : C.Hom D G), C.Over p s)
    (natural : ∀ D F (s : C.Hom D G) (f : C.Hom F D),
      (a F (C.then' f s)).val = C.then' f (a D s).val) :
    ∃ t : C.Over p (C.id G), ∀ D (s : C.Hom D G), (a D s).val = C.then' s t.val := by
  refine ⟨a G (C.id G),fun D s => ?_⟩
  have h := natural G D (C.id G) s
  rw [C.right] at h
  exact h
end Cat

-- Independent bridge: the raw simultaneous substitutions of Zero are a
-- category. This does not assert that untyped arrows preserve contracts.
open K10.Z
def raw : Cat Nat where
  Hom i j := Sub j i
  id _ := Term.var
  then' a b := sub a ∘ b
  left a := by funext i; exact sub_id _
  right _ := rfl
  assoc a b c := by funext i; exact (sub_sub a b (c i)).symm

-- Positive classification by semantic probes leaves the choice of actual
-- syntax open: 2 equal meanings may have 1 or 2 different derivations.
theorem noInverse {X Y : Type} (run : X → Y) (a b : X) (e : run a = run b)
    (ne : a ≠ b) : ¬∃ print : Y → X, ∀ t, print (run t) = t := by
  rintro ⟨p,h⟩
  exact ne ((h a).symm.trans ((congrArg p e).trans (h b)))

end Yuta.Primitives.Syntax

namespace Yuta.Primitives
open K10.Z K10.Z.Boundaries
theorem noSourceFromCode : ¬ ∃ rebuild : Option K7.Code → Term 0,
    ∀ t, rebuild (executable t) = t := by
  apply Syntax.noInverse executable _ _ emittedSame
  intro e
  have alias : onlyType = valueFamily := Term.app.inj e |>.2
  have z := (Term.lam.inj alias).2.2.2
  contradiction
end Yuta.Primitives

#print axioms Yuta.Primitives.rescanTest
#print axioms Yuta.Primitives.verifyInvariant
#print axioms Yuta.Primitives.Storage.unidentifiable
#print axioms Yuta.Primitives.Register.sameMove
#print axioms Yuta.Primitives.noSourceFromCode

namespace Yuta.Primitives
open K1 K10 K10.Z K10.UseTree
set_option maxHeartbeats 1600000

-- A complete set of three yes/no tests for the demand quotient.
def probe (d : D) :=
  (accepts .index d, accepts (.pass .ghostReuse) d, accepts (.pass .erased) (d*E))
theorem three (a b : D) : Same a b ↔ probe a = probe b := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨fun _ => rfl,fun _ => rfl⟩ |
      exact ⟨fun h => by have z := congrArg (fun d : D => (d.get 0,d.get 1)) h; contradiction,
        fun h => by contradiction⟩

theorem extra (a b : D) (h : Same a b)
    (r : a.get 1 = 1 ↔ b.get 1 = 1) : a = b := by
  have l := (channels a).1.symm.trans
    ((congrArg (fun d : D => d.get 0) h).trans (channels b).1)
  have z : a.get 1 = 0 ↔ b.get 1 = 0 := by
    rw [← (channels a).2,← (channels b).2,h]
  apply fields
  rw [l]
  generalize a.get 1 = x at r z ⊢
  generalize b.get 1 = y at r z ⊢
  cases x <;> cases y <;> simp_all <;> contradiction

-- No prior choice of a "compressed" arithmetic can separate M from R
-- by evaluating an expression and testing a binder.
inductive Polynomial where
  | arg
  | const (v : D)
  | add (f g : Polynomial)
  | mul (f g : Polynomial)
def Polynomial.eval (d : D) : Polynomial → D
  | .arg => d
  | .const v => v
  | .add f g => eval d f + eval d g
  | .mul f g => eval d f * eval d g
theorem poly {a b : D} (h : Same a b) (p : Polynomial) :
    Same (p.eval a) (p.eval b) := by
  induction p with
  | arg => exact h
  | const => rfl
  | add _ _ l r => exact plus l r
  | mul _ _ l r => exact times l r

theorem fullAbstract (a b : D) :
    (∀ p : Polynomial, ∀ c, accepts c (p.eval a) = accepts c (p.eval b)) ↔ Same a b := by
  constructor
  · intro h
    apply (profile a b).mpr
    unfold fingerprint
    have t (c : Mode) : accepts c a = accepts c b := h .arg c
    simp only [t]
  · exact fun h p c => test _ _ (poly h p) c

-- Even complete knowledge of the operational monoid of words allows
-- distinct additive accounts when costs are not observed.
def cost (n : Nat) (w : List Unit) := n * w.length
theorem additive (n : Nat) (u v : List Unit) :
    cost n (u++v) = cost n u + cost n v := by simp [cost,Nat.mul_add]
theorem differentCost : cost 1 [()] ≠ cost 2 [()] := by decide

-- Who makes the choice? Equal possible returns, different guaranteed success.
def canForce (owner : Bool) (p : Bool → Prop) :=
  if owner then ∃ x, p x else ∀ x, p x
theorem ownerMatters :
    canForce true (fun x => x = true) ∧ ¬canForce false (fun x => x = true) := by
  simp [canForce]
end Yuta.Primitives
#print axioms Yuta.Primitives.extra
#print axioms Yuta.Primitives.fullAbstract
#print axioms Yuta.Primitives.Syntax.Cat.sectionAtId

namespace Yuta.Primitives.Loan
open Research.K70.Rights K10.Buffer
variable {n : Nat}

-- The complete acceptance relation is a mathematical observation. These
-- probes refer to independently supplied snapshots, not repeated real returns.
def answers (d : Reader) (v : Vector Nat n) (k : Key) (p : Ticket × Ticket) :=
  (step d v (.recover p.1 p.2) (.lent k v)).isSome

theorem identityFromReturns (a b : Reader) (v w : Vector Nat n) (k j : Key) :
    (∀ p, answers a v k p = answers b w j p) ↔ k = j := by
  constructor
  · intro h
    have yes : answers a v k (left k,right k) = true :=
      (exactReturn ..).mpr ⟨rfl,rfl⟩
    rw [h] at yes
    have pair := (exactReturn b w w j (left k) (right k)).mp yes
    exact congrArg Ticket.key pair.1
  · rintro rfl ⟨l,r⟩
    simp [answers,step]; split <;> rfl

def bound : List (Ticket × Ticket) → Nat
  | [] => 0
  | p::ps => max (p.1.key.generation+1) (bound ps)

theorem high (ps : List (Ticket × Ticket)) (p : Ticket × Ticket) (mem : p ∈ ps) :
    p.1.key.generation < bound ps := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [bound]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · have z := ih h; omega

theorem unseen (d : Reader) (v : Vector Nat n) (ps : List (Ticket × Ticket)) :
    ∃ k j : Key, k ≠ j ∧ ∀ p ∈ ps, answers d v k p = answers d v j p := by
  have no (k : Key) (h : bound ps ≤ k.generation) (p : Ticket × Ticket)
      (mem : p ∈ ps) : answers d v k p = false := by
    cases e : answers d v k p with
    | false => rfl
    | true =>
      have z := (exactReturn d v v k p.1 p.2).mp e
      have g : p.1.key.generation = k.generation := congrArg (fun t => t.key.generation) z.1
      have r := high ps p mem
      omega
  refine ⟨⟨0,0,bound ps,0⟩,⟨0,0,bound ps+1,0⟩,?_,?_⟩
  · intro h
    have e : bound ps = bound ps + 1 := congrArg Key.generation h
    omega
  · intro p mem
    exact (no _ (Nat.le_refl _) p mem).trans (no _ (Nat.le_succ _) p mem).symm

theorem readerUnique (a b : Reader) : a = b := by
  cases a with
  | mk f p =>
    cases b with
    | mk g q =>
      have e : @f = @g := by
        funext n v i
        exact (p v i).trans (q v i).symm
      cases e
      rfl

end Yuta.Primitives.Loan
#print axioms Yuta.Primitives.Loan.readerUnique
#print axioms Yuta.Primitives.Loan.unseen

namespace Yuta.Primitives
open K10 K10.Z K10.Z.Boundaries
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def typeView (t : Term 0) : Option (Term 0) := (check t).map (fun a => norm a.1)
theorem inferLeft : typeView (link idx byOtherType onlyType) = some (.pi .once lin unitTy unitTy) := rfl
theorem inferRight : typeView (link idx byOtherType valueFamily) = some (.pi .once lin fnTy fnTy) := rfl

-- Even a partial decoder defined only on emitted *successful* programs cannot
-- recover the normalized result for every checked term.
theorem noTypeFromCode :
    ¬∃ dec : K7.Code → Term 0, ∀ (t : Term 0) (c : K7.Code) (a : Term 0),
      executable t = some c → typeView t = some a → dec c = a := by
  rintro ⟨dec,h⟩
  have ok : (executable (link idx byOtherType onlyType)).isSome = true := rfl
  obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ok
  have l := h _ _ _ e inferLeft
  have r := h _ _ _ (emittedSame.symm.trans e) inferRight
  have eq := (Term.pi.inj (l.symm.trans r)).2.2.1
  contradiction
end Yuta.Primitives
#print axioms Yuta.Primitives.noTypeFromCode
