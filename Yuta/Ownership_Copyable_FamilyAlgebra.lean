import Yuta.Kernel_Paired
import Yuta.Ownership_ResourceOrigin_ResourceAlgebra
import Yuta.Ownership_ResourceOrigin_CompositionBalance

/-! Structural resource obligations for introduction and elimination.
The elimination model interprets field visits, not arbitrary branch bodies. -/
namespace Yuta.FamilyAlgebra
open Yuta.Term Yuta.Typing Yuta.Admission Yuta.Metatheory Yuta.ResourceAlgebra
open YutaUsage (Grant)

open Yuta (Paired)

attribute [local simp] Paired.nil_iff Paired.cons_nil Paired.cons_iff

variable {D : Fams} {S : Scope} {live : Bool} {ms : List Grant} {xs : List Expr} {u : Uses}

def fieldCharge (D : Fams) (S : Scope) (live : Bool) (p : Grant × Expr) (w : Uses) :=
  ∃ v, Admit D S (Demand.input live p.1) p.2 v ∧ w = times p.1.weight v

/-- Decompose the actual charges; the grants already include both channels. -/
theorem charges (h : Hands D S live ms xs u) :
    ∃ ws : List Uses, Paired (fieldCharge D S live)
      (ms.zip xs) ws ∧ u = ws.foldr plus zero := by
  induction xs generalizing ms u with
  | nil => cases h; exact ⟨[],.nil,rfl⟩
  | cons x xs ih =>
    cases h with
    | useCons a _ r =>
      obtain ⟨ws,hs,rfl⟩ := ih r
      exact ⟨_ :: ws,.cons ⟨_,a,rfl⟩ hs,rfl⟩

theorem reuse (g : Ctx) (ws : List Uses) :
    Reusable g (ws.foldr plus zero) ↔ ∀ w ∈ ws, Reusable g w := by
  induction ws with
  | nil => simp [reusableZero]
  | cons w ws ih => simp [Composition.combine,ih]

theorem intro_fields {k j} (h : Admit D S live (.intro k j xs) u) (g : Ctx) :
    ∃ f r, ∃ ws : List Uses, D.sig.find k = some f ∧ f.shape.rows[j]? = some r ∧
      Paired (fieldCharge D S live) (((r.fields.map (Field.binding k)).map Binder.mode).zip xs) ws ∧
      u = ws.foldr plus zero ∧ (Reusable g u ↔ ∀ w ∈ ws, Reusable g w) := by
  cases h with
  | useIntro fd tag args _ =>
    obtain ⟨ws,hs,rfl⟩ := charges args
    exact ⟨_,_,ws,fd,tag,hs,rfl,reuse g ws⟩

def legal : Field → Bool → Prop
  | .stored _, true => False
  | _, _ => True

theorem routes (k : String) (m : Expr) (s : Branch) (fs : List Field) (bs : List Bool) :
    (∃ t, grow k m s fs bs = .ok t) ↔ Paired legal fs bs := by
  induction fs generalizing s bs with
  | nil => cases bs <;> simp [grow,throw]
  | cons f fs ih =>
    cases bs with
    | nil => simp [grow,throw]
    | cons b bs => cases b <;> cases f <;> simp [grow,ih,legal,throw]

variable {R T : Type} (A : Space R) (obs : R → T)
  (congr : ∀ a b c d, obs a = obs c → obs b = obs d →
    obs (A.join a b) = obs (A.join c d))

include congr in
theorem framed (a b : R) : Preserves obs (exchange A a b) ↔ obs a = obs b := by
  constructor
  · intro h
    have e := h _ _ ⟨A.empty,rfl,rfl⟩
    rwa [A.comm a,A.comm b,A.unit,A.unit] at e
  · rintro h _ _ ⟨z,rfl,rfl⟩
    exact congr a z b z h rfl

theorem branch_iff (n : Nat) (key : String) (ps : List Expr) (row : Row) (bits : List Bool) (m : Expr) :
    (∃ t, Typing.branchScope n key ps row bits m = .ok t) ↔
    bits.take n = List.replicate n false ∧ bits.length = row.fields.length ∧
    Paired legal (row.fields.drop n) (bits.drop n) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨first,len,g⟩ := scopeOK h
    exact ⟨first,len,(routes ..).mp ⟨t,g⟩⟩
  · rintro ⟨first,len,h⟩
    obtain ⟨t,g⟩ := (routes key m { originals := ps.reverse } _ _).mpr h
    exact ⟨t,scopeOf first len g⟩

/-- A row may be visited with any route admitted by the kernel. Each
field operation can be observed separately, including intermediate steps. -/
def visit (F : Family) (n : Nat) (op : Field → Bool → Step R) (f : Step R) : Prop :=
  ∃ row ∈ F.rows, ∃ bs t k m ps, Typing.branchScope n k ps row bs m = .ok t ∧
    ∃ p ∈ (row.fields.drop n).zip (bs.drop n), f = op p.1 p.2

private theorem select {x : Field} {b : Bool} (ok : legal x b) {fs : List Field}
    (mem : x ∈ fs) : ∃ bs, Paired legal fs bs ∧ (x,b) ∈ fs.zip bs := by
  have skip (ys : List Field) : Paired legal ys (ys.map fun _ => false) := by
    induction ys with
    | nil => exact .nil
    | cons y ys ih => exact .cons (by cases y <;> trivial) ih
  induction fs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨b :: ys.map (fun _ => false),.cons ok (skip ys),List.mem_cons_self ..⟩
    obtain ⟨bs,h,q⟩ := ih m
    exact ⟨false :: bs,.cons (by cases y <;> trivial) h,List.mem_cons_of_mem _ q⟩

include congr in
theorem local_iff (F : Family) (n : Nat) (op : Field → Bool → Step R) :
    (∀ f, Built A (visit F n op) f → Preserves obs f) ↔
    ∀ row ∈ F.rows, ∀ x ∈ row.fields.drop n, ∀ b, legal x b → Preserves obs (op x b) := by
  rw [conservation A obs congr]
  constructor
  · intro h row hr x hx b hb
    obtain ⟨bs,q,m⟩ := select hb hx
    have len := q.size
    rw [List.length_drop] at len
    have pos : 0 < (row.fields.drop n).length := List.length_pos_of_mem hx
    rw [List.length_drop] at pos
    let bits := List.replicate n false ++ bs
    have d : bits.drop n = bs := by simp [bits]
    obtain ⟨t,e⟩ := (branch_iff n "" [] row bits (.univ 0)).mpr
      ⟨by simp [bits],by simp [bits]; omega,by rwa [d]⟩
    exact h _ ⟨row,hr,bits,t,"",.univ 0,[],e,(x,b),by rwa [d],rfl⟩
  · rintro h _ ⟨row,hr,bs,t,k,m,ps,e,p,hp,rfl⟩
    exact h row hr _ (List.of_mem_zip hp).1 _
      ((Paired.iff_zip.mp ((branch_iff n k ps row bs m).mp ⟨t,e⟩).2.2).2 p hp)


include congr in
/-- For exchanges it suffices to check unframed inputs and outputs.
No cancellation, natural coordinates, or runtime rights are assumed. -/
theorem exchanges (F : Family) (n : Nat) (a b : Field → Bool → R) :
    (∀ f, Built A (visit F n (fun x d => exchange A (a x d) (b x d))) f →
      Preserves obs f) ↔
    ∀ row ∈ F.rows, ∀ x ∈ row.fields.drop n, ∀ d, legal x d → obs (a x d) = obs (b x d) := by
  simp only [local_iff A obs congr,framed A obs congr]

/-- Each visit can move a different stock between two owners. -/
theorem ownership (F : Family) (n : Nat) (stock : Field → Bool → R) :
    ∀ f, Built (owners A) (visit F n (fun x d => transfer A (stock x d))) f →
      Preserves (total A) f := by
  apply (local_iff (owners A) (total A) (by
    intro a b c d i j; rw [regroup,regroup,i,j]) F n _).mpr
  intro row hr x hx d hd
  exact transfers A _ (.atom ⟨_,rfl⟩)

/-- A whole operation can hide an intermediate violation. -/
theorem endpoints :
    let put := exchange natural 0 1
    let take := exchange natural 1 0
    time put take = (fun x y => x = y) ∧ ¬ Preserves id put := by
  constructor
  · funext x y
    apply propext
    constructor
    · rintro ⟨_,⟨a,rfl,rfl⟩,b,h,rfl⟩
      simp [natural] at h ⊢
      exact h
    · rintro rfl
      exact ⟨1+x,⟨x,by simp [natural],rfl⟩,x,rfl,by simp [natural]⟩
  · intro h
    have e := h _ _ ⟨0,rfl,rfl⟩
    exact Nat.zero_ne_one e

private theorem branchScopes {n k cs bills} (h : Branches D S live n k cs bills) :
    ∀ c ∈ cs, ∃ ps m t, Typing.branchScope n k ps c.1.1 c.2.1 m = .ok t := by
  induction cs generalizing bills with
  | nil => simp
  | cons c cs ih =>
    cases h with
    | useBranch e _ r => exact List.forall_mem_cons.mpr ⟨⟨_,_,_,e⟩,ih r⟩

/-- Every field visit on a branch in a checked elimination is a generator. -/
theorem elim_visits {k bits m arms x} (h : Admit D S live (.elim k bits m arms x) u)
    (op : Field → Bool → Step R) :
    ∃ f, D.sig.find k = some f ∧
      ∀ c ∈ f.shape.rows.zipIdx.zip (bits.zip arms),
      ∀ p ∈ (c.1.1.fields.drop f.params).zip (c.2.1.drop f.params),
      Built A (visit f.shape f.params op) (op p.1 p.2) := by
  cases h with
  | useElim fd _ _ _ _ branches =>
    refine ⟨_,fd,?_⟩
    intro c hc p hp
    obtain ⟨ps,m,t,e⟩ := branchScopes branches c hc
    have hr := (List.of_mem_zip hc).1
    refine .atom ⟨c.1.1,?_,c.2.1,t,k,m,ps,e,p,hp,rfl⟩
    simpa using List.mem_map_of_mem (f := Prod.fst) hr

#print axioms elim_visits
#print axioms intro_fields
#print axioms branch_iff
#print axioms local_iff
#print axioms exchanges
#print axioms ownership
#print axioms endpoints

end Yuta.FamilyAlgebra
