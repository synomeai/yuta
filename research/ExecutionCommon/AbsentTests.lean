import Absent
import GenerateTests

/-! Equal source terms may denote equal data at different addresses. -/
namespace PhysicalSub.AbsentTests
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule
open SharedHeap (readSet entry)

def A := Expr.univ 1
def ty := Expr.sigma linear linear A A
def term := Expr.pack ty (.univ 0) (.univ 0)
def fields : Stack := [⟨linear,.unit⟩,⟨linear,.unit⟩]
def book : Book := ⟨[.pair linear linear fields,.pair linear linear fields],fun _ => term,fun _ => ty⟩
def hist : History := [(.pair,fields),(.pair,fields)]
def ctx : Ctx := [⟨reuse,ty⟩]
def env (i : Nat) : Rho := [some ⟨reuse,.ptr i⟩]
def jobs (_ : Unit) : List Job := [⟨linear,.var 0,some (.var 0),delta 0⟩]
def src (i : Nat) : PhysicalSub.World Unit := fun j => entry hist (env i) (jobs j) []
def layout : Layout Unit := fun _ => id

theorem good (D : Fams) : ∀ t ∈ jobs (), Good (Param.flat D.sig) ctx t := by
  intro t mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl,.var rfl⟩

theorem supplied (D : Fams) {i : Nat} (lt : i < 2) :
    Stock D.sig book ctx (fun _ => term) (env i) (bill (jobs ())) (readSet (jobs ())) := by
  refine ⟨rfl,?_⟩
  rintro (_|k) read
  · refine ⟨⟨reuse,.ptr i⟩,⟨reuse,ty⟩,rfl,rfl,rfl,rfl,⟨.address,?_⟩,?_,?_⟩
    · intro j e; cases e; exact lt
    · intro _ j _
      exact ⟨ty,.refl,by simp [ty,A,OneContext.copies]⟩
    · intro bad; cases bad
  · simp [readSet,trees,jobs,Trees.reads,Tree.reads] at read

-- Both stores are valid for exactly the same physical rows.
def heap : Store := ⟨2,[(1,.pair,fields),(0,.pair,fields)]⟩
theorem roots {i j : Nat} (seen : Live.Visible (src i ()) j) : j = i := by
  change Flow.ReadsAt hist [⟨reuse,.ptr i⟩] j at seen
  generalize eq : ([⟨reuse,.ptr i⟩] : Stack) = xs at seen
  induction seen with
  | root m => rw [← eq] at m; simp [vals] at m; exact m
  | field _ hit m _ =>
    simp [hist] at hit
    grind [fields]

theorem alias : ¬Absent layout (src 0) 0 ∧ Absent layout (src 1) 0 := by
  constructor
  · exact fun h => h () 0 (.root (List.mem_cons_self ..)) rfl
  · intro j i v
    have eq := roots v
    change i ≠ 0
    omega

theorem safe {i : Nat} (lt : i < 2) : Safe layout (src i) heap := by
  obtain ⟨_,_,init⟩ := OwnedStore.empty
  obtain ⟨_,_,_,a⟩ := Owner.fresh .nil init (.pair,fields)
  obtain ⟨_,_,_,b⟩ := Owner.fresh (.cons (by decide) .nil) a (.pair,fields)
  apply identity (s := heap) _ b
  intro j
  apply Live.iff_reads.mpr
  refine ⟨.cons (by decide) (.cons (by decide) .nil),rfl,?_⟩
  intro n read
  have h := roots read
  subst n
  match i with
  | 0 | 1 => exact ⟨_,rfl,rfl⟩
  | _+2 => omega

-- At exactly the same job, context, term substitution and heap,
-- changing only the concrete environment changes the legality of drop.
theorem different :
    ¬ Safe layout (src 0) (erase heap 0) ∧ Safe layout (src 1) (erase heap 0) := by
  have hit : Has heap 0 := ⟨_,rfl⟩
  exact ⟨mt (returnIff (safe (i := 0) (by decide)) hit).mp alias.1,
    (returnIff (safe (i := 1) (by decide)) hit).mpr alias.2⟩

theorem via (D : Fams) {i : Nat} (lt : i < 2) :
    Absent layout (src i) 0 ↔ ∀ k l,
      Lifetime.Via hist book (fun _ => term) (env i) (readSet (jobs ())) k l → l ≠ 0 :=
  groupIff (jobs := jobs) (starts := fun _ => []) (ρ := id)
    (good D) (supplied D lt) (ids := [()]) (by simp)
    (List.Perm.refl _) (fun _ => rfl) (fun _ _ _ => rfl)

#print axioms different
#print axioms via
end PhysicalSub.AbsentTests

namespace PhysicalSub.AbsentTests
open Generate.Tests
-- Two ordinary compiled splits. Release the first shell immediately and
-- let the second lane use the same address before either result returns.
#guard Id.run do
  let some o := Fused.compile d (.split (pairV .index) A (.var 0)) A | return false
  let blocks := fun _ : Bool => o.program.blocks
  let m : Machine Bool := ⟨blank,fun _ => ([],o.program.entry)⟩
  let some mid := execute blocks m [.next false 0,.next false 91,.next false 0] | return false
  if (Arena.Pop.get mid.mem.rows 91).isNone then return false
  let some freed := advance blocks mid (.drop 91) | return false
  if !(freed.mem.rows.isEmpty) then return false
  let some done := execute blocks freed [.next true 0,.next true 91,.next true 0,
    .drop 91,.next false 0,.next true 0,.next true 0,.next false 0] | return false
  return done.mem.rows.isEmpty && [true,false].all fun j =>
    match done.ctrl j with
    | ([⟨_,.unit⟩],[]) => true
    | _ => false
end PhysicalSub.AbsentTests
