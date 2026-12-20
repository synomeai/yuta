import research.K5

namespace Research.K6
open Yuta.K2 Yuta.K2.Conv Yuta.Mixed Yuta.K1

namespace Encoded
-- Len is a reusable index carrier. B is an abstract family, R the answer.
def len : Term n := .pi .many .linear (.univ 0) (.univ 0)
def family := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse len (.univ 0))
def fields (u : Mode) := Ctx.bind (.bind family .reuse len) u (.app (.var 1) (.var 0))

-- B, R ⊢ (n : Len) → B n ⊸ R
def handler (u : Mode) : Term 2 :=
  .pi .once .reuse len (.pi .once u (.app (.var 2) (.var 0)) (.var 2))
def package (u : Mode) : Term 1 :=
  .pi .once .ghostReuse (.univ 0) (.pi .once .linear (handler u) (.var 1))

-- B, n, b ⊢ λR. λk. k n b
def pack (u : Mode) (calls : Calls := .once) : Term 3 :=
  .lam calls .ghostReuse (.univ 0)
    (.lam .once .linear (ren (up (fun (_ : Fin 1) => (2 : Fin 3))) (handler u))
      (.app (.app (.var 0) (.var 3)) (.var 2)))

def hidden (u : Mode) := Ctx.bind family .linear (package u)
-- Independently checked consumer. Input context B, package, R, handler.
def consumerCtx (u : Mode) :=
  Ctx.bind (.bind (hidden u) .ghostReuse (.univ 0)) .linear
    (ren (up (fun (_ : Fin 1) => (1 : Fin 2))) (handler u))
def split : Term 4 := .app (.app (.var 2) (.var 1)) (.var 0)

-- Returning another package at the very same universe needs a larger answer slot.
def repackAnswer (u : Mode) : Term 2 := .app (.var 0) (wk (package u))
-- Delay opening p until the next consumer supplies R and k.
-- λ R k. p R (λ n b. k n b)
def relay (u : Mode) (calls : Calls := .once) : Term 2 :=
  .lam calls .ghostReuse (.univ 0)
    (.lam .once .linear (ren (up (fun (_ : Fin 1) => (1 : Fin 2))) (handler u))
      (.app (.app (.var 2) (.var 1))
        (.lam .once .reuse len
          (.lam .once u (.app (.var 4) (.var 0))
            (.app (.app (.var 2) (.var 1)) (.var 0))))))

-- The outer consumer ignores both fields and tries opening p again.
def twice (u : Mode) : Term 4 :=
  .app (.app (.var 2) (.var 1))
    (.lam .once .reuse len
      (.lam .once u (.app (.var 4) (.var 0))
        (.app (.app (.var 4) (.var 3)) (.var 2))))
end Encoded

-- A boundary package has a parameter context followed by two dependent fields.
-- Images of the parameters and both fields are checked together.
namespace Boundary
variable {n m : Nat}

structure Shape (n : Nat) where
  base : Ctx n
  first : Mode
  A : Term n
  second : Mode
  B : Term (n+1)

def Shape.ctx (S : Shape n) := Ctx.bind (.bind S.base S.first S.A) S.second S.B

def components (params : Sub n m) (x y : Term m) : Sub (n+2) m :=
  Fin.cases y (Fin.cases x params)

theorem dependent (S : Shape n) (params : Sub n m) (x y : Term m) :
    sub (components params x y) (lookup S.ctx 0) =
      inst (sub (under params) S.B) x := by
  change sub _ (wk S.B) = _
  unfold wk inst
  rw [sub_ren,sub_sub]
  apply congrArg (fun σ => sub σ S.B)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact (inst_wk (params j) x).symm

structure Candidate (S : Shape n) (Δ : Ctx m) where
  σ : Sub (n+2) m

namespace Candidate
variable {S : Shape n} {Δ : Ctx m} (a : Candidate S Δ) (fuel : Nat)

def column (i : Fin (n+2)) :=
  (scan fuel Δ (a.σ i)).getD (fun _ => 0,.typeOnly)

def matrix : Mat D m (n+2) := fun i j => (a.column fuel j).1 i
def plans (j : Fin (n+2)) := (a.column fuel j).2

def slot (i : Fin (n+2)) : Bool :=
  match Conv.infer fuel Δ (a.σ i) with
  | none => false
  | some T => (scan fuel Δ (a.σ i)).isSome &&
      decide (reduce fuel T = reduce fuel (sub a.σ (lookup S.ctx i)))

def accept : Bool :=
  formed fuel S.ctx && formed fuel Δ && decide (∀ i, a.slot fuel i = true) &&
    checkBounds (modes S.ctx) (modes Δ) (a.matrix fuel)

theorem certified (h : a.accept fuel = true) :
    Context S.ctx ∧ Context Δ ∧
    Transport S.ctx Δ a.σ (a.matrix fuel) (a.plans fuel) ∧
    Maps (modes S.ctx) (modes Δ) (a.matrix fuel) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,checkBounds_exact] at h
  obtain ⟨⟨⟨g,d⟩,slots⟩,fit⟩ := h
  refine ⟨contextSound g,contextSound d,⟨?_,?_,safeOfMaps fit⟩,fit⟩
  · intro i
    have e := slots i
    unfold slot at e
    cases ht : Conv.infer fuel Δ (a.σ i) <;> simp [ht] at e
    exact ⟨_,Conv.sound ht,meets e.2⟩
  · intro i
    have e := slots i
    unfold slot at e
    cases ht : Conv.infer fuel Δ (a.σ i) <;> simp [ht] at e
    cases hs : scan fuel Δ (a.σ i) with
    | none => simp [hs] at e
    | some col =>
      simp only [matrix,plans,column,hs,Option.getD_some]
      exact scanSound hs

-- The consumer is checked without seeing either component's implementation.
theorem unpack (h : a.accept fuel = true) {t T : Term (n+2)} {v p}
    (client : Summary S.ctx t T v p) :
    ∃ U, Join U (sub a.σ T) ∧
      Summary Δ (sub a.σ t) U (act (a.matrix fuel) v) (p.sub (a.plans fuel)) := by
  obtain ⟨_,ctx,tr,fit⟩ := a.certified fuel h
  exact client.subst ctx tr (fit _ client.ok)

theorem eraseUnpack (h : a.accept fuel = true) {t T : Term (n+2)} {v p}
    (client : Summary S.ctx t T v p) {c : Code (width S.ctx)}
    {r : Fin (width S.ctx) → Code (width Δ)}
    (src : emit (layout S.ctx) p = some c)
    (images : Projects (layout S.ctx) (layout Δ) (a.plans fuel) r) :
    ∃ U, Join U (sub a.σ T) ∧
      Summary Δ (sub a.σ t) U (act (a.matrix fuel) v) (p.sub (a.plans fuel)) ∧
      emit (layout Δ) (p.sub (a.plans fuel)) = some (c.replace r) := by
  obtain ⟨_,ctx,tr,fit⟩ := a.certified fuel h
  exact client.projectSub ctx tr fit src images

end Candidate

-- Public results may mention parameters. The two private fields cannot escape.
theorem publicType (params : Sub n m) (x y : Term m) (R : Term n) :
    sub (components params x y) (wk (wk R)) = sub params R := by
  unfold wk
  rw [sub_ren,sub_ren]
  rfl

theorem unpackPublic {S : Shape n} {Δ : Ctx m} {params : Sub n m} {x y : Term m}
    {fuel : Nat} (h : (Candidate.mk (S := S) (Δ := Δ) (components params x y)).accept fuel = true)
    {t : Term (n+2)} {R : Term n} {v p} (client : Summary S.ctx t (wk (wk R)) v p) :
    ∃ U d q, Join U (sub params R) ∧ Summary Δ (sub (components params x y) t) U d q := by
  let a : Candidate S Δ := ⟨components params x y⟩
  obtain ⟨U,j,k⟩ := a.unpack fuel h client
  rw [← publicType params x y R]
  exact ⟨U,_,_,j,k⟩

-- Substituting an outer environment before or after unpacking gives the same term.
theorem unpackSub {l : Nat} (τ : Sub m l) (params : Sub n m) (x y : Term m)
    (body : Term (n+2)) :
    sub τ (sub (components params x y) body) =
      sub (components (sub τ ∘ params) (sub τ x) (sub τ y)) body := by
  rw [sub_sub]
  apply congrArg (fun σ => sub σ body)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

end Boundary
namespace Buffer
open Linked Ownership K5

-- A K5 cell stores the length. The payload lives in this model's sidecar.
-- A successful response supplies both the witness and a right to the new head.
structure Owned (out : Packet 2) (p n : Nat) where
  bytes : Vector UInt8 n
  head : (out.slots 0).addr = p
  size : (out.heap p).value = some n
  held : out.localRights p = some (out.slots 0).gen

abbrev Parcel (out : Packet 2) (p : Nat) := Σ n, Owned out p n

def repack {out p} (x : Parcel out p) : Parcel out p :=
  match x with
  | ⟨n,b⟩ => ⟨n,b⟩

theorem roundTrip {out p} (x : Parcel out p) : repack x = x := by cases x; rfl

theorem uniqueLength {out p} (x y : Parcel out p) : x.1 = y.1 :=
  Option.some.inj (x.2.size.symm.trans y.2.size)

-- No success package can be obtained from denial under this request.
def Delivered {b : Provider} {a : Packet 1} {p n : Nat} (bytes : Vector UInt8 n) :
    Reply 1 → Prop
  | .denied old => old = a ∧ (a.heap p).value.isSome = true
  | .granted out => ∃ buf : Owned out p n, buf.bytes = bytes ∧
      dropHead b out (out.slots 0) = some (pop out) ∧
      (pop out).slots = a.slots ∧ (pop out).localRights p = none ∧
      ((pop out).heap p).gen = (a.heap p).gen + 1

theorem deliver {b : Provider} (law : Laws .available b)
    {a : Packet 1} {frame : Rights} (h : Backed (ctx 0) a frame)
    (p : Nat) {n : Nat} (bytes : Vector UInt8 n) :
    Delivered (b := b) (a := a) (p := p) bytes (request b a p n) := by
  have post := grantOK h (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) p n
  rw [(law.alloc a p n).resolve_right (by simp)]
  cases e : grant a p n with
  | denied old =>
    rw [e] at post
    exact ⟨post.1,post.2.2⟩
  | granted out =>
    rw [e] at post
    obtain ⟨backed,head,tail,val,_⟩ := post
    have right := backed.holds 0
    obtain ⟨_,gone,gen⟩ := popOK backed
    rw [head] at right gone gen
    exact ⟨⟨bytes,by rw [head],val,by rw [head]; exact right⟩,
      rfl,law.release backed,funext tail,gone,gen⟩

theorem freed {out : Packet 2} (p : Nat) (old : Parcel out p) : ¬ Nonempty (Parcel
      {out with heap := (pop out).heap, localRights := (pop out).localRights} p) := by
  rintro ⟨⟨n,b⟩⟩
  have e := b.held
  simp [pop,Ownership.put,old.2.head] at e

end Buffer
end Research.K6
