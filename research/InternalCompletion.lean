import YutaCore.Integration
import YutaCheck.Check
import YutaRun.Derive

/-! B4.2g. Type-valued relations and their realizers in the existing core. -/
namespace InternalCompletion
open YutaCore YutaUsage YutaCheck
variable {n m : Nat} {g : Ctx n} {h : Ctx m}
  {x y A : Term n} {B : Term (n+1)} {b c : Mode} {p q : Plan n}

-- A single global budget. Neither component has to consume the other
-- component's free variables. B need not be a closed predicate.
structure Joint (g : Ctx n) (b c : Mode) (A : Term n) (B : Term (n+1))
    (x y : Term n) (p q : Plan n) : Prop where
  ctx : WellFormed g
  valid : ValidCtx g
  formed : IsType g (.sigma b c A B)
  allowed : Valid (.sigma b c A B)
  left : AtType g x A
  right : AtType g y (inst B x)
  vx : Valid x
  vy : Valid y
  useX : Uses g b.consumes x p
  useY : Uses g c.consumes y q
  total : Budget g (Plan.pack b c p q).demand

theorem packIff :
    Accepted g (.pack (.sigma b c A B) x y) (.sigma b c A B) (.pack b c p q) ↔
      Joint g b c A B x y p q := by
  constructor
  · intro a
    obtain ⟨_,ty,_⟩ := a.typed.derives
    obtain ⟨_,vx,vy⟩ := a.source
    cases ty with
    | pack _ _ head tx jx ty jy =>
      obtain ⟨rfl,rfl,u,v⟩ := head.join.sigmaParts
      obtain ⟨_,vl,vr⟩ := v
      cases a.usage with
      | pack _ px py =>
        exact ⟨a.typed.context,a.context,a.typed.expected,a.expected,
          ⟨_,tx,jx.trans u.flip⟩,⟨_,ty,jy.trans ⟨_,vr.subst (single x),vl.subst (single x)⟩⟩,vx,vy,px,py,a.budget⟩
  · intro z
    obtain ⟨_,_,s,l⟩ := z.formed.formed
    obtain ⟨_,tx,jx⟩ := z.left
    obtain ⟨_,ty,jy⟩ := z.right
    exact ⟨⟨z.ctx,z.formed,_,.pack s l .refl tx jx ty jy,Path.refl.join⟩,
      z.valid,⟨z.allowed,z.vx,z.vy⟩,z.allowed,.pack .refl z.useX z.useY,z.total⟩

theorem transport {s : Sub n m} {r : Plan.Images n m}
    (z : Joint g b c A B x y p q) (w : Admissible g h s r (.pack b c p q)) :
    Joint h b c (sub s A) (sub (under s) B) (sub s x) (sub s y)
      (p.replace r) (q.replace r) :=
  packIff.mp ((packIff.mpr z).substitute w)

def lin := Mode.pass .linear
def era := Mode.pass .erased

theorem erasedCode (p q : Plan n) :
    YutaRun.emit (.pack lin era p q) =
      (YutaRun.emit p).map (fun code => .pair code .absent) := by
  simp only [YutaRun.emit,lin,era,Mode.live]
  cases YutaRun.emit p <;> rfl

-- A : U0, R : (a : A) -> (b : A) -> U0, x y : A, h : R x y.
-- The two arguments of R are indices. The witness itself is linear erased.
def carrier : Ctx 1 := .bind .nil .index (.univ 0)
def relation : Term 1 :=
  .pi .many .index (.var 0) (.pi .many .index (.var 1) (.univ 0))
def inputs : Ctx 4 :=
  .bind (.bind (.bind carrier .index relation) lin (.var 1)) lin (.var 2)
def source (mode : Mode) : Ctx 5 :=
  .bind inputs mode (.app (.app (.var 2) (.var 1)) (.var 0))
def spec (mode : Mode) : Term 5 :=
  .sigma lin lin (.var 4) (.sigma lin mode (.var 5)
    (.app (.app (.var 5) (.var 1)) (.var 0)))
def bundle (mode : Mode) (i j : Fin 5) : Term 5 :=
  .pack (spec mode) (.var i)
    (.pack (.sigma lin mode (.var 4) (.app (.app (.var 4) (.var i.succ)) (.var 0)))
      (.var j) (.var 0))

def attempt (src dst : Mode) (i j : Fin 5) :=
  check 4 (source src) (bundle dst i j) (spec dst)

def plan : Plan 5 := .pack lin lin (.var 2) (.pack lin era (.var 1) (.var 0))
theorem exactPair : Accepted (source era) (bundle era 2 1) (spec era) plan :=
  sound (fuel := 4) (by rfl)

example : attempt era era 1 2 = .error (.rejected .mismatch) := by rfl
example : attempt era .index 2 1 = .error (.rejected .budget) := by rfl
example : attempt era lin 2 1 = .error (.rejected .budget) := by rfl
example : attempt .index .index 2 1 = .ok
    (.pack lin lin (.var 2) (.pack lin .index (.var 1) .missing)) := by rfl
example : attempt lin lin 2 1 = .ok
    (.pack lin lin (.var 2) (.pack lin lin (.var 1) (.var 0))) := by rfl
example : YutaRun.Derive.project 4 (spec era) =
    .ok (.pair .data (.pair .data .off)) := by rfl
example : plan.demand 0 = era.weight ∧ plan.demand 1 = lin.weight ∧
    plan.demand 2 = lin.weight ∧ plan.demand 3 = 0 ∧ plan.demand 4 = 0 :=
  by refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Grade.ext <;> decide

open YutaRun in
example : (emit plan).map (eval 5 [.absent,.atom .right 8,.atom .left 7,.absent,.absent]) =
    some (.ok (.pair (.atom .left 7) (.pair (.atom .right 8) .absent))) := by rfl

-- A concrete relation, with no assumed proof or primitive identity type:
-- x : A ⊢ (x, λ P. λ u. u) : Σ z:A. Π P:(A → U0). P z ⊸ P x
def singleInput : Ctx 2 := .bind carrier lin (.var 0)
def selfSpec (mode : Mode) : Term 2 :=
  .sigma lin mode (.var 1)
    (.pi .once .index (.pi .many .index (.var 2) (.univ 0))
      (.pi .once lin (.app (.var 0) (.var 1)) (.app (.var 1) (.var 3))))
def reflexive : Term 2 :=
  .lam .once .index (.pi .many .index (.var 1) (.univ 0))
    (.lam .once lin (.app (.var 0) (.var 1)) (.var 0))
def selfPack (mode : Mode) : Term 2 := .pack (selfSpec mode) (.var 0) reflexive
def dropEvidence (mode : Mode) : Term 2 :=
  .split (selfPack mode) (.var 2) (.var 1)
def twice (mode : Mode) : Term 2 :=
  .pack (.sigma lin mode (.var 1) (.var 2)) (.var 0) (.var 0)
def ghost := Mode.pass .ghostReuse

theorem built : Accepted singleInput (selfPack era) (selfSpec era)
    (.pack lin era (.var 0) (.lam .index (.lam lin (.var 0)))) :=
  sound (fuel := 4) (by rfl)

example : check 4 singleInput (dropEvidence era) (.var 1) = .error (.rejected .binder) := by rfl
example : (check 4 singleInput (dropEvidence .index) (.var 1)).isOk = true := by rfl
example : check 4 singleInput (dropEvidence ghost) (.var 1) = .error (.rejected .sharing) := by rfl
example : check 4 singleInput (twice .index) (.sigma lin .index (.var 1) (.var 2)) =
    .ok (.pack lin .index (.var 0) .missing) := by rfl
example : check 4 singleInput (twice era) (.sigma lin era (.var 1) (.var 2)) =
    .error (.rejected .budget) := by rfl

-- Compare ordinary sharable evidence with a malformed linear function.
-- x:A, second field : A ⊸ A ⊸ A, where the closure itself is reusable.
def fnSpec (mode : Mode) : Term 2 :=
  .sigma lin mode (.var 1)
    (.pi .many lin (.var 2) (.pi .once lin (.var 3) (.var 4)))
def badFn : Term 2 := .lam .many lin (.var 1) (.lam .once lin (.var 2) (.var 1))
def badPack (mode : Mode) := Term.pack (fnSpec mode) (.var 0) badFn

def shareSpec : Term 2 :=
  .sigma lin ghost (.var 1)
    (.pi .many .index (.pi .many .index (.var 2) (.univ 0))
      (.pi .once lin (.app (.var 0) (.var 1)) (.app (.var 1) (.var 3))))
def shareProof : Term 2 :=
  .lam .many .index (.pi .many .index (.var 1) (.univ 0))
    (.lam .once lin (.app (.var 0) (.var 1)) (.var 0))
def getValue : Term 2 :=
  .split (.pack shareSpec (.var 0) shareProof) (.var 2) (.var 1)


example : (check 4 singleInput (badPack .index) (fnSpec .index)).isOk = true := by rfl
example : check 4 singleInput (badPack era) (fnSpec era) = .error (.rejected .binder) := by rfl
example : check 4 singleInput (badPack ghost) (fnSpec ghost) = .error (.rejected .binder) := by rfl
theorem extract : Accepted singleInput getValue (.var 1)
    (.split lin ghost (.pack lin ghost (.var 0) (.lam .index (.lam lin (.var 0)))) (.var 1)) :=
  sound (fuel := 4) (by rfl)

-- CS9-style roundtrip. Here A : U0, and both operations are on A.
-- R(f,g) = Π z:A. Π P:A→U0. P (g (f z)) ⊸ P z
def endo {k : Nat} (a : Term k) : Term k := .pi .many lin a (wk a)
def roundtrip : Term 3 :=
  .pi .many .index (.var 2)
    (.pi .once .index (.pi .many .index (.var 3) (.univ 0))
      (.pi .once lin (.app (.var 0) (.app (.var 2) (.app (.var 3) (.var 1))))
        (.app (.var 1) (.var 2))))
def codec : Term 1 :=
  .sigma lin lin (endo (.var 0)) (.sigma lin ghost (endo (.var 1)) roundtrip)
def direct : Term 1 := .lam .many lin (.var 0) (.var 0)
def roundProof : Term 1 :=
  .lam .many .index (.var 0)
    (.lam .once .index (.pi .many .index (.var 1) (.univ 0))
      (.lam .once lin (.app (.var 0) (.var 1)) (.var 0)))
def realize (f g : Term 1) : Term 1 :=
  .pack codec f (.pack (inst (.sigma lin ghost (endo (.var 1)) roundtrip) f) g roundProof)
def indirect : Term 1 := .lam .many lin (.var 0) (.app (wk direct) (.var 0))
example : check 0 carrier (realize direct direct) codec = .error .unknown := by rfl
example : (check 8 carrier (realize direct direct) codec).isOk = true := by rfl
example : (check 8 carrier (realize indirect direct) codec).isOk = true := by rfl

-- Internally quantified constructor inputs. The law is checked by conversion
-- under binders. No axiom, opaque evidence variable, or equation replayer.
def pairTy {k : Nat} (a : Term k) := Term.sigma lin lin a (wk a)
def pairFn (rev : Bool) : Term 1 :=
  .lam .many lin (pairTy (.var 0)) (.split (.var 0) (pairTy (.var 2))
    (.pack (pairTy (.var 3)) (.var (if rev then 0 else 1)) (.var (if rev then 1 else 0))))
-- A f g x y P
def original : Term 6 := .pack (pairTy (.var 5)) (.var 2) (.var 1)
def law : Term 3 :=
  .pi .many .index (.var 2) (.pi .once .index (.var 3)
    (.pi .once .index (.pi .many .index (pairTy (.var 4)) (.univ 0))
      (.pi .once lin (.app (.var 0) (.app (.var 3) (.app (.var 4) original)))
        (wk (.app (.var 0) original)))))
def rest : Term 2 := .sigma lin ghost (endo (pairTy (.var 1))) law
def format : Term 1 := .sigma lin lin (endo (pairTy (.var 0))) rest
-- A x y P
def evidence : Term 1 :=
  .lam .many .index (.var 0) (.lam .once .index (.var 1)
    (.lam .once .index (.pi .many .index (pairTy (.var 2)) (.univ 0))
      (.lam .once lin (.app (.var 0) (.pack (pairTy (.var 3)) (.var 2) (.var 1))) (.var 0))))
def submit (f g : Bool) : Term 1 :=
  .pack format (pairFn f) (.pack (inst rest (pairFn f)) (pairFn g) evidence)
def trial (f g : Bool) := check 12 carrier (submit f g) format
-- Close the last parameter. No contract or proof assumptions remain.
def closed (f g : Bool) :=
  check 16 .nil (.lam .many .index (.univ 0) (submit f g))
    (.pi .many .index (.univ 0) format)
def args : Ctx 3 := .bind singleInput lin (.var 1)
def client (f g : Bool) : Term 3 :=
  .split (wk (wk (submit f g))) (pairTy (.var 3))
    (.split (.var 0) (pairTy (.var 5))
      (.app (.var 1) (.app (.var 3)
        (.pack (pairTy (.var 6)) (.var 5) (.var 4)))))
def checked (f g : Bool) := check 16 args (client f g) (pairTy (.var 2))
open YutaRun
def fnCode (rev : Bool) : Code :=
  .lam true (.split (.slot 0) (.pair (.slot (if rev then 0 else 1)) (.slot (if rev then 1 else 0))))
def image (f g : Bool) : Code :=
  .split (.pair (fnCode f) (.pair (fnCode g) .absent))
    (.split (.slot 0) (.app (.slot 1) (.app (.slot 3) (.pair (.slot 5) (.slot 4)))))

-- Executable checks, not a theorem of completeness of check.
def compare (f g : Bool) : Bool :=
  match trial f g, closed f g, checked f g with
  | .ok _, .ok _, .ok p => f == g && emit p == some (image f g)
  | .error (.rejected .mismatch), .error (.rejected .mismatch),
    .error (.rejected .mismatch) => f != g
  | _,_,_ => false
#guard [false,true].all fun f => [false,true].all fun g => compare f g

-- Only the two diagonal images are issued above. The other two are
-- counterfactual VM executions, to show what the certificate prevents.
theorem behavior (f g : Bool) (a b : Origin) (x y : UInt8) :
    eval 32 [.atom b y,.atom a x,.absent] (image f g) =
    .ok (if f = g then .pair (.atom a x) (.atom b y)
          else .pair (.atom b y) (.atom a x)) := by
  cases f <;> cases g <;> rfl

-- A many-call erased thunk can expose reusable evidence of a neutral
-- result type. It must not turn a single-use assumption into a factory.
def boxed : Term 5 :=
  .sigma lin lin (.var 4) (.sigma lin ghost (.var 5)
    (.pi .many .index (.univ 0) (wk (.app (.app (.var 5) (.var 1)) (.var 0)))))
def box : Term 5 :=
  .pack boxed (.var 2)
    (.pack (.sigma lin ghost (.var 4)
      (.pi .many .index (.univ 0) (wk (.app (.app (.var 4) (.var 3)) (.var 0)))))
      (.var 1) (.lam .many .index (.univ 0) (.var 1)))

-- Check a proof factory by rebuilding a closed-over-indices witness.
def wrappedSpec : Term 2 :=
  .sigma lin ghost (.var 1)
    (.pi .many .index (.univ 0) (wk
      (.pi .once .index (.pi .many .index (.var 2) (.univ 0))
        (.pi .once lin (.app (.var 0) (.var 1)) (.app (.var 1) (.var 3))))))
def wrapped : Term 2 :=
  .pack wrappedSpec (.var 0) (.lam .many .index (.univ 0) (wk reflexive))
example : check 4 (source era) box boxed = .error (.rejected .capture) := by rfl
example : attempt ghost ghost 2 1 = .error (.rejected .sharing) := by rfl
example : (check 4 singleInput (.split wrapped (.var 2) (.var 1)) (.var 1)).isOk = true := by rfl

theorem manyCannotCapture {v : Plan (n+1)} {t : Term (n+1)} {i : Fin n}
    (u : Uses g true (.lam .many b A t) (.lam b v))
    (one : (modes g i).weight.get 0 = 1) : (v.demand i.succ).get 0 = 0 := by
  cases u with
  | lam _ _ cap =>
    rcases cap rfl i with e|e
    · rw [one] at e; cases e
    · exact e

theorem realizable :
    (∃ z, Accepted g (.pack (.sigma b c A B) x y) (.sigma b c A B) z) ↔
      ∃ p q, Joint g b c A B x y p q := by
  constructor
  · rintro ⟨z,a⟩
    have u := a.usage
    cases u with
    | pack head _ _ =>
      obtain ⟨rfl,rfl,_,_⟩ := head.join.sigmaParts
      exact ⟨_,_,packIff.mp a⟩
  · rintro ⟨p,q,j⟩
    exact ⟨_,packIff.mpr j⟩

end InternalCompletion
