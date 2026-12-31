import Cut

/-! Use the existing Holds relation at both live and erased fields.
Machine.dispatchAt passes an absent value through all three folds. -/
namespace AutoRegion.Cut
open Surface.Machine Yuta.Term Yuta.Observation Yuta.Metatheory YutaUsage
open Yuta.Admission (Fams place)

def ChildRoutes (f : Yuta.Typing.Decl) (ps : Routes) :=
  ∀ (j : Nat) (r : Row), f.shape.rows[j]? = some r →
    ∃ bits, ps[j]? = some bits ∧ bits.length = r.fields.length ∧
      ∀ (i : Nat), bits[i]? = some true →
        ∃ m ix, r.fields[i]? = some (.child m ix)

private theorem childType {d k seen xs} {fs : List Field} {m ix} {i : Nat}
    (args : Yuta.Typing.Insts d [] seen (fs.map (Field.binding k)) xs)
    (field : fs[i]? = some (.child m ix)) :
    ∃ t indices, xs[i]? = some t ∧ Yuta.Typing.Types d [] t (.fam k indices) := by
  induction fs generalizing i seen xs with
  | nil => simp at field
  | cons b fs ih =>
    cases args with
    | cons head rest =>
      cases i with
      | zero =>
        simp at field
        subst b
        simp only [Field.binding,subst,mapVars] at head
        exact ⟨_,_,rfl,head⟩
      | succ i => exact ih (i := i) rest (by simpa using field)


theorem treeShape {D : Fams} {k : String} {f : Yuta.Typing.Decl} {ps : Routes}
    (sig : Yuta.Typing.Tidy D.sig) (decl : D.sig.find k = some f) (routes : ChildRoutes f ps)
    {v t on} (h : Holds D on v t)
    {indices} (ty : Yuta.Typing.Types D.sig [] t (.fam k indices)) : Tree ps v := by
  induction h generalizing indices with
  | absent => exact .absent
  | type q h => exact (noType sig q h ty (.refl _) rfl (by simp)).elim
  | pair q =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (Yuta.Typing.multiType sig ty q).form
    cases Canonical.Join.head (q.symm.trans r) rfl rfl
  | fn q =>
    rw [place] at q
    obtain ⟨_,_,q⟩ := (Yuta.Typing.multiType sig ty q).form
    cases Canonical.Join.head q rfl rfl
  | @node _ key j xs vs _ f0 r path found tag flen vlen has ih =>
    obtain ⟨f',r',df,dr,fields,eq⟩ := (Yuta.Typing.multiType sig ty path).form
    cases Canonical.Join.head eq rfl rfl
    cases found.symm.trans decl
    cases found.symm.trans df
    cases tag.symm.trans dr
    obtain ⟨bits,pick,len,recField⟩ := routes j r tag
    refine .node pick (by omega) ?_
    intro x mem
    obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_zip, Prod.mk.injEq] at e
    simp only [List.length_zip,Nat.lt_min] at lt
    obtain ⟨m,ix,field⟩ := recField i ((List.getElem?_eq_getElem lt.2).trans (congrArg some e.2))
    obtain ⟨t,indices,atTerm,typed⟩ := childType fields field
    exact ih i _ t x field atTerm ((List.getElem?_eq_getElem lt.1).trans (congrArg some e.1))
      typed


private theorem childOfGrow {key motive s fs bits scope} (h : Yuta.Term.grow key motive s fs bits = .ok scope)
    {i : Nat} (recurs : bits[i]? = some true) :
    ∃ m ix, fs[i]? = some (.child m ix) := by
  induction bits generalizing i fs s with
  | nil => simp at recurs
  | cons bit bits ih =>
    cases fs with
    | nil => simp [Yuta.Term.grow,throw] at h
    | cons a fs =>
      cases bit with
      | false =>
        cases i with
        | zero => simp at recurs
        | succ i => exact ih (i := i) (fs := fs) (by rw [Yuta.Term.grow] at h; exact h) recurs
      | true =>
        cases a with
        | stored => rw [Yuta.Term.grow] at h; contradiction
        | child m ix =>
          cases i with
          | zero => exact ⟨m,ix,rfl⟩
          | succ i => exact ih (i := i) (fs := fs) (by rw [Yuta.Term.grow] at h; exact h) recurs

-- The checked eliminator already certifies widths and child positions.
-- The erased case is covered by Tree.absent, without a new premise.
theorem routesOfElimination {d g k ps motive arms f params}
    (e : Yuta.Typing.Elimination d g k ps motive arms f params) : ChildRoutes f ps := by
  intro j r tag
  have lt := (List.getElem?_eq_some_iff.mp tag).choose
  have pick := List.getElem?_eq_getElem (l := ps) (i := j) (by rw [e.routes]; exact lt)
  have arm := List.getElem?_eq_getElem (l := arms) (i := j) (by rw [e.arms]; exact lt)
  have row : f.shape.rows.zipIdx[j]? = some (r,j) := by simp [tag]
  obtain ⟨_,scope,_⟩ := Yuta.Typing.selected e.methods (List.mem_of_getElem? (zipAt row (zipAt pick arm)))
  obtain ⟨pref,len,grow⟩ := Yuta.Typing.scopeOK scope
  refine ⟨_,pick,len,?_⟩
  intro i hit
  by_cases lo : i < f.params
  · have front := congrArg (fun bs => bs[i]?) pref
    simp [lo,hit] at front
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
    obtain ⟨m,ix,p⟩ := childOfGrow grow (i := a) (by simpa using hit)
    rw [List.getElem?_drop] at p
    exact ⟨m,ix,p⟩

theorem typedThrough {D : Fams} {ctx k ps motive arms f params}
    (sig : Yuta.Typing.Tidy D.sig) (e : Yuta.Typing.Elimination D.sig ctx k ps motive arms f params)
    {x t indices} (h : Holds D true x t) (ty : Yuta.Typing.Types D.sig [] t (.fam k indices))
    {g h' u qs as bs cs} (laws : Laws g h' u ps qs as bs cs) (n : Nat) :
    Composes (dispatchAt n g ps as) (dispatchAt n h' qs bs) (dispatchAt (n+1) u qs cs) x :=
  through laws (treeShape sig e.found (routesOfElimination e) h ty) n

#print axioms treeShape
#print axioms routesOfElimination
#print axioms typedThrough
end AutoRegion.Cut
