import Yuta.Kernel.FamilySubjectReduction
import Yuta.Kernel.PlacementPreservation
import research.FamilyStates

/-! What a row determines before a motive or arm body is chosen.
The enumeration is a specification only. Generators use a single map. -/
namespace FamilyStates.Iota
open Yuta.Term Yuta.Typing Yuta.Metatheory

/-- Independent choices only at direct recursive positions. -/
def masks : List Field → Routes
  | [] => [[]]
  | f::fs =>
    let tail := masks fs
    tail.map (false :: ·) ++ (if child f then tail.map (true :: ·) else [])

private theorem prepend {xs : Routes} (h : xs.Nodup) (b : Bool) :
    (xs.map (b :: ·)).Nodup :=
  List.pairwise_map.mpr (h.imp fun neq e => neq (List.cons.inj e).2)

theorem distinct (fs : List Field) : (masks fs).Nodup := by
  induction fs with
  | nil => simp [masks]
  | cons f fs ih =>
    simp only [masks]
    split
    · refine List.nodup_append.mpr ⟨prepend ih _,prepend ih _,?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp
    · rw [List.append_nil]; exact prepend ih _

theorem count (fs : List Field) : (masks fs).length = 2 ^ (fs.filter child).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp [masks,List.filter_cons,child,ih,Nat.pow_succ,Nat.mul_two]

theorem legal {k : String} {m : Expr} {s : Branch} {fs : List Field} {p : List Bool} :
    (∃ out, grow k m s fs p = .ok out) ↔ p ∈ masks fs := by
  induction fs generalizing s p with
  | nil => cases p <;> simp [grow,masks,throw]
  | cons f fs ih =>
    cases p with
    | nil => cases f <;> simp [grow,masks,child,throw]
    | cons b p => cases f <;> cases b <;> simp [grow,masks,child,throw,ih]

theorem uniformMask (r : Row) (b : Bool) :
    mask b r ∈ masks r.fields := by
  unfold mask
  induction r.fields with
  | nil => simp [masks]
  | cons f fs ih =>
    cases f <;> cases b <;> simp_all [masks,child]

/-- The parameter prefix is forced. The remaining choices do not depend
on the key, the actual parameters, or the motive. -/
theorem scope_iff {n : Nat} {k : String} {ps : List Expr} {r : Row} {p : List Bool} {m : Expr} :
    (∃ s, Yuta.Typing.branchScope n k ps r p m = .ok s) ↔
      p.take n = List.replicate n false ∧ p.length = r.fields.length ∧
      p.drop n ∈ masks (r.fields.drop n) := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨a,b,c⟩ := scopeOK h
    exact ⟨a,b,legal.mp ⟨s,c⟩⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨s,e⟩ := (legal (s := {originals := ps.reverse}) (k := k) (m := m)).mpr c
    exact ⟨s,scopeOf a b e⟩

variable {d : Sig} {g : Ctx} {k : String} {j : Nat} {xs bs : List Expr}
  {f : Decl} {r : Row} {A m x : Expr} {p : Routes}

/-- Once a constructor is selected, its argument telescope and result
indices are determined even if the final type was converted. -/
theorem intro_iff (found : d.find k = some f) (tag : f.shape.rows[j]? = some r) :
    Types d g (.intro k j xs) A ↔
      Insts d g [] (r.fields.map (Field.binding k)) xs ∧
      Join (.fam k (r.result.map (Yuta.Term.subst xs.reverse))) A := by
  constructor
  · intro h
    obtain ⟨_,_,fd,tr,args,eq⟩ := h.form
    cases fd.symm.trans found
    cases tr.symm.trans tag
    exact ⟨args,eq⟩
  · exact fun ⟨args,eq⟩ => .conv (.intro found tag args) eq

/-- Invert the final conversion once. The motive and methods are the
remaining obligations of an eliminator at a chosen subject. -/
theorem elim_iff (found : d.find k = some f) :
    Types d g (.elim k p m bs x) A ↔
      ∃ ix, Types d g x (.fam k ix) ∧ Elimination d g k p m bs f (ix.take f.params) ∧
        Join (apps m (ix ++ [x])) A := by
  constructor
  · intro h
    obtain ⟨_,o,e⟩ := h.origin
    cases o with
    | elim fd rs len t j sz idle mt ms =>
      cases fd.symm.trans found
      exact ⟨_,.conv t j,⟨found,rs,len,sz,idle,⟨_,mt⟩,ms⟩,e⟩
  · exact fun ⟨_,t,elim,e⟩ => .conv (elim.at t (.refl _) rfl) e

/-- Any checked constructor-eliminator cut selects a permitted mask.
The head step and the declarative iota rule give the same typed term. -/
theorem typedDispatch (sig : Tidy d)
    (h : Types d g (.elim k p m bs (.intro k j xs)) A) :
    ∃ f r b path, d.find k = some f ∧ f.shape.rows[j]? = some r ∧
      bs[j]? = some b ∧ p[j]? = some path ∧
      path.drop f.params ∈ masks (r.fields.drop f.params) ∧
      let t := Expr.elim k p m bs (.intro k j xs)
      let y := apps b (inputs k p m bs xs path)
      step t = some y ∧ Red t y ∧ Types d g y A := by
  obtain ⟨f,_,_,e,t,_⟩ := h.elimination
  obtain ⟨_,r,fd,tag,args,_⟩ := t.form
  cases fd.symm.trans e.found
  have lt := (List.getElem?_eq_some_iff.mp tag).choose
  have arm := List.getElem?_eq_getElem (e.arms ▸ lt)
  have path := List.getElem?_eq_getElem (e.routes ▸ lt)
  have z : f.shape.rows.zipIdx[j]? = some (r,j) := by simp [tag]
  obtain ⟨s,scope,_⟩ := selected e.methods (List.mem_of_getElem? (zipAt z (zipAt path arm)))
  obtain ⟨_,len,legalPath⟩ := scope_iff.mp ⟨s,scope⟩
  have size := len.trans (by simpa using (instLength args).symm : r.fields.length = xs.length)
  have run := dispatch (id := k) (m := m) arm path size
  exact ⟨f,r,_,_,e.found,tag,arm,path,legalPath,run,.iota arm path size,
    parallelType sig h (headPar run)⟩

open Yuta.Admission
variable {D : Fams} {S : Yuta.Admission.Scope} {u : Uses}

/-- The application of a family has no runtime bill. Its parameters still
have to satisfy the declared copying requirements. -/
theorem family_checked (found : D.sig.find k = some f) :
    TermOK D S (.fam k xs) A u ↔
      Insts D.sig S.ctx [] (f.shape.indices.map Binder.index) (xs.map S.at_) ∧
      Join (.univ 0) (S.at_ A) ∧
      (∃ w, Hands D S false (f.shape.indices.map fun _ => .index) xs w) ∧
      Filled D.sig S.ctx (D.need k) (xs.map S.at_) ∧ u = zero ∧ Budget S.frame zero := by
  unfold TermOK Judgment
  rw [atFam]
  constructor
  · rintro ⟨t,h,b⟩
    obtain ⟨_,o,e⟩ := t.origin
    cases o with
    | fam fd args =>
      cases fd.symm.trans found
      cases h with
      | useFam fd' a z =>
        cases fd'.symm.trans found
        exact ⟨args,e,⟨_,a⟩,z,rfl,b⟩
  · rintro ⟨args,e,⟨_,a⟩,z,rfl,b⟩
    exact ⟨.conv (.fam found args) e,.useFam found a z,b⟩

/-- The stored and recursive fields supply one telescope for both
instantiation after placement and charging before placement. -/
theorem intro_checked (found : D.sig.find k = some f) (tag : f.shape.rows[j]? = some r) :
    TermOK D S (.intro k j xs) A u ↔
      let tel := r.fields.map (Field.binding k)
      let ys := xs.map S.at_
      Insts D.sig S.ctx [] tel ys ∧ Join (.fam k (r.result.map (Yuta.Term.subst ys.reverse))) (S.at_ A) ∧
      Hands D S true (tel.map Binder.mode) xs u ∧ Filled D.sig S.ctx (D.need k) ys ∧ Budget S.frame u := by
  unfold TermOK Judgment
  simp only [atIntro,intro_iff found tag]
  constructor
  · rintro ⟨⟨a,b⟩,h,c⟩
    cases h with
    | useIntro fd tr args z =>
      cases fd.symm.trans found
      cases tr.symm.trans tag
      exact ⟨a,b,args,z,c⟩
  · rintro ⟨a,b,args,z,c⟩
    exact ⟨⟨a,b⟩,.useIntro found tag args z,c⟩

/-- Build a branch without rechecking its layout. Invalid masks have
already been excluded by construction. -/
def generated (k : String) (m : Expr) (r : Row) (b : Bool) :
    {s : Branch // Yuta.Term.branchScope k r (mask b r) m = .ok s} :=
  match h : grow k m {} r.fields (mask b r) with
  | .ok s => ⟨s,Ordered.scopeZero.mpr (scopeOf rfl (by simp [mask]) h)⟩
  | .error _ => by
    exfalso
    obtain ⟨s,e⟩ := (legal (k := k) (m := m) (s := {})).mpr (uniformMask r b)
    rw [h] at e
    contradiction

theorem generated_eq (k m r b) : (generated k m r b).val =
    (grow k m {} r.fields (mask b r)).toOption.getD {} := by
  rw [(built (generated k m r b).property).1]
  rfl

/-- The same indexed row passes the structural uniformity test with
two different parameter prefixes. The motive type depends on that choice. -/
theorem parameterChoice :
    let shape : Family := ⟨[.univ 0],[⟨[.stored (.index (.univ 0))],[.var 0]⟩]⟩
    uniform 0 shape = true ∧ uniform 1 shape = true ∧
      Yuta.Typing.motiveTy "F" ⟨"F",0,none,shape⟩ 0 ≠
      Yuta.Typing.motiveTy "F" ⟨"F",1,none,shape⟩ 0 := by
  intro shape
  exact ⟨rfl,rfl,fun h => by cases h⟩

namespace Choice

abbrev decl : Decl := ⟨"Unit",0,none,⟨[],[⟨[],[]⟩]⟩⟩
abbrev data : Fams := ⟨{fams := [decl]},fun _ => []⟩
abbrev obj := Expr.fam "Unit" []
abbrev value := Expr.intro "Unit" 0 []
abbrev motive := Expr.lam .many .index obj (.univ 1)
abbrev cut (a : Expr) := Expr.elim "Unit" [[]] motive [a] value
abbrev emptyScope : Yuta.Admission.Scope := ⟨[],[],.var⟩

private theorem method {a : Expr} (ty : Types data.sig [] (emptyScope.at_ a) (.univ 1))
    (use : Admit data emptyScope true a zero) :
    TermOK data emptyScope (cut a) (.univ 1) zero ∧ step (cut a) = some a := by
  have fd : data.sig.find "Unit" = some decl := rfl
  have subject : Types data.sig [] value obj := .intro (row := ⟨[],[]⟩) fd rfl .nil
  have beta : Join (.app motive value) (.univ 1) :=
    (headPar (show step (.app motive value) = some (.univ 1) by simp [step,subst,mapVars])).join
  have sc : Yuta.Typing.branchScope 0 "Unit" [] ⟨[],[]⟩ [] motive = .ok {} := rfl
  refine ⟨⟨?_,?_,Yuta.Typing.Budget.nil⟩,rfl⟩
  · change Types data.sig [] (cut (emptyScope.at_ a)) (.univ 1)
    apply Derivation.conv _ beta
    have mt : Types data.sig [] motive (decl.motive "Unit" [] 2) := by
      simp [Decl.motive,Yuta.Typing.motiveTy,decl,given,subst,mapVars]
      exact .lam (.fam fd .nil) .univ
    refine .elim (ix := []) (l := 2) fd rfl rfl subject (.refl _) rfl .zero mt
      (.branch sc .zero ?_ .empty)
    simpa [Branch.armType,Branch.expected,Branch.goal,given,decl,lift,mapVars,motive,obj,
      apps,value] using (Derivation.conv ty beta.symm)
  · have em : Admit data emptyScope false motive zero :=
      .useLam (v := zero) (by intro h; contradiction)
        (.useFam fd .useNil (by intro i h; cases h)) .useUniv (by intro h; contradiction)
    have bill : Demand.logical.elim zero [([],zero)] = zero := by
      funext i; apply YutaUsage.Grade.ext; intro c; match c with | 0 | 1 => rfl
    rw [← bill]
    exact .useElim fd rfl rfl em (.useIntro (row := ⟨[],[]⟩) fd rfl .useNil (by intro i h; cases h))
      (.useBranch sc use .useEmpty)

/-- Even at a fixed motive, input and bill the data declaration
cannot select an implementation of the branch. -/
theorem differentAnswers :
    let a := Expr.univ 0
    let b := Expr.pi .once .index a a
    TermOK data emptyScope (cut a) (.univ 1) zero ∧
    TermOK data emptyScope (cut b) (.univ 1) zero ∧
    step (cut a) = some a ∧ step (cut b) = some b ∧ ¬ Join a b := by
  intro a b
  have l := method (a := a) .univ .useUniv
  have r := method (a := b) (.pi .univ .univ)
    (.usePi (by intro h; contradiction) .useUniv .useUniv)
  exact ⟨l.1,r.1,l.2,r.2,fun h => by
    have ne := h.unique (by simp [a,normal]) (by simp [a,b,normal])
    simp [a,b] at ne⟩

/-- Raw iota uses a tag and arity, never the declaration table.
Even a missing family can take this step, but cannot be typed. -/
theorem rawStep {d : Sig} (missing : d.find "Unit" = none) (a : Expr) :
    Red (cut a) a ∧ ∀ g A, ¬ Types d g (cut a) A := by
  refine ⟨?_,fun g A h => ?_⟩
  · exact Red.iota (bits := []) (b := a) (xs := []) (bs := [a]) (p := [[]])
      (key := "Unit") (j := 0) (m := motive) rfl rfl rfl
  · obtain ⟨_,_,_,e,_⟩ := h.elimination
    cases missing.symm.trans e.found

end Choice

#print axioms distinct
#print axioms count
#print axioms scope_iff
#print axioms generated
#print axioms family_checked
#print axioms intro_checked
#print axioms elim_iff
#print axioms typedDispatch
#print axioms parameterChoice
#print axioms Choice.differentAnswers
#print axioms Choice.rawStep

end FamilyStates.Iota
