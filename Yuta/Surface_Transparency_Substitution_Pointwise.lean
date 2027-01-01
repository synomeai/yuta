import Yuta.Surface_Transparency_OpenTransparency

namespace PureYuta
open Yuta.Term Yuta.Metatheory Yuta.Admission.Many

variable {s : Yuta.Typing.Sig} {g : Ctx} {k : YutaUsage.Calls} {m : YutaUsage.Grant}
  {A B f h : Expr}

/-- Applying related functions to related arguments, including dependent results. -/
theorem OpenEq.applyRelated (eq : OpenEq s g (.pi k m A B) f h)
    {θ x} (env : Valid s.fams hidden.reading hidden.reading θ g) (arg : Related s (image θ A) x) :
    Related s (image (Yuta.Admission.Many.bind θ x) B)
      (fun i => .app (sides θ f h i) (x i)) := by
  obtain ⟨P,p,v⟩ := eq θ env
  obtain ⟨D,R,dom,total,cod,rfl⟩ := p.ofPi good.given (k := k) (b := m)
    (a := image θ A) (e := fun i => run (up (θ i)) B) (.eq fun i => runPi ..)
  obtain ⟨E,e,dx⟩ := arg
  cases dom.unique good.given e
  obtain ⟨Q,q⟩ := total x dx
  rw [bindOpen]
  exact ⟨Q,cod x Q q,v x dx Q q⟩

variable (d : Yuta.Typing.Declared s) (closed : s.holes = []) (wf : Yuta.Typing.Formed s g)
include d closed wf

/-- At every related input it suffices to compare both functions on the
same right-hand argument. The left application is transported by typing. -/
theorem ofPointwiseJoin (typed : Yuta.Typing.Types s g f (.pi k m A B))
    (agree : ∀ θ, Valid s.fams hidden.reading hidden.reading θ g → ∀ x, Related s (image θ A) x →
      Join (erase (.app (run (θ true) f) (x true)))
           (erase (.app (run (θ true) h) (x true)))) :
    OpenEq s g (.pi k m A B) f h := by
  intro θ env
  obtain ⟨P,p,v⟩ := fundamentalBody d closed wf typed env
  refine ⟨P,p,?_⟩
  obtain ⟨D,R,dom,_,cod,rfl⟩ := p.ofPi good.given (k := k) (b := m)
    (a := image θ A) (e := fun i => run (up (θ i)) B) (.eq fun i => runPi ..)
  intro x dx Q q
  refine Means.closed good.given (cod x Q q) ?_ (v x dx Q q)
  intro i
  cases i
  · exact Conv.refl _
  · exact agree θ env x ⟨D,dom,dx⟩

variable {key : String} {family : Yuta.Typing.Decl}
  (fresh : key ≠ Yuta.Typing.self) (lookup : s.find key = some family)
  (params : family.params = 0) (empty : ∀ r ∈ family.shape.rows, r.fields = [])

omit d closed wf in
include fresh lookup params empty in
theorem canonicalEnum {t : Tup Bool} (rel : Related s (fun _ => .fam key []) t) :
    ∃ j r, family.shape.rows[j]? = some r ∧ Same t (fun _ => .intro key j []) := by
  obtain ⟨P,p,z⟩ := rel
  obtain ⟨a,I,_,find,_,_,_,_,rfl⟩ := p.ofFam good.given fresh
    (xs := []) (.eq fun i => rfl)
  have e : a = family := Option.some.inj (find.symm.trans lookup)
  subst a
  obtain ⟨j,r,ys,atJ,same,_,_,fields⟩ := z.unfold Yuta.Admission.Many.Step.mono
  rw [empty r (List.mem_of_getElem? atJ),params,List.drop_zero,List.drop_zero] at fields
  cases fields
  exact ⟨j,r,atJ,same⟩

include fresh lookup params empty in
/-- For a finite enumeration, one application and erased joinability
characterize OpenEq. The two substitutions and arguments may differ. -/
theorem enumIff (typed : Yuta.Typing.Types s g f (.pi k m A (.fam key []))) :
    OpenEq s g (.pi k m A (.fam key [])) f h ↔
    ∀ θ, Valid s.fams hidden.reading hidden.reading θ g → ∀ x, Related s (image θ A) x →
      Join (erase (.app (run (θ false) f) (x false)))
           (erase (.app (run (θ true) h) (x true))) := by
  have use {u} (eq : OpenEq s g (.pi k m A (.fam key [])) f u)
      (θ) (env : Valid s.fams hidden.reading hidden.reading θ g) (x) (arg : Related s (image θ A) x) :
      Join (erase (.app (run (θ false) f) (x false)))
           (erase (.app (run (θ true) u) (x true))) := by
    have r := eq.applyRelated env arg
    rw [show image (Yuta.Admission.Many.bind θ x) (.fam key []) = (fun _ => .fam key []) by funext i; simp [image]] at r
    obtain ⟨_,_,_,same⟩ := canonicalEnum fresh lookup params empty r
    exact Join.trans (same false) (Join.symm (same true))
  refine ⟨fun eq => use eq,fun agree => ofPointwiseJoin d closed wf typed ?_⟩
  intro θ env x arg
  have refl := Yuta.Admission.Many.OpenTransparency.selfRelated d closed wf typed
  exact (use refl θ env x arg).symm.trans (agree θ env x arg)

/-- An enumeration argument can be eliminated one constructor at a time.
The result may itself be a function or depend on that constructor. -/
theorem inputIff {src : String} {input : Yuta.Typing.Decl}
    (ne : src ≠ Yuta.Typing.self) (find : s.find src = some input)
    (zero : input.params = 0)
    (rows : ∀ r ∈ input.shape.rows, r.fields = [] ∧ r.result = [])
    (typed : Yuta.Typing.Types s g f (.pi k m (.fam src []) B)) :
    OpenEq s g (.pi k m (.fam src []) B) f h ↔
    ∀ j r, input.shape.rows[j]? = some r →
      let c := Expr.intro src j []
      OpenEq s g (Yuta.Term.subst [c] B) (.app f c) (.app h c) := by
  have place (θ : Yuta.Admission.Many.Env Bool) (c : Expr) :
      image θ (Yuta.Term.subst [c] B) = image (Yuta.Admission.Many.bind θ (image θ c)) B := by
    funext i
    exact Yuta.Admission.Many.OpenTransparency.plugRun _ _ _
  have apps (θ : Yuta.Admission.Many.Env Bool) (c : Expr) :
      sides θ (.app f c) (.app h c) = fun i => Expr.app (sides θ f h i) (image θ c i) := by
    funext i
    cases i <;> simp [sides,image]
  constructor
  · intro eq j r atJ c θ env
    obtain ⟨fields,result⟩ := rows r (List.mem_of_getElem? atJ)
    have ctor : Yuta.Typing.Types s g (.intro src j []) (.fam src []) := by
      have args : Yuta.Typing.Insts s g [] (r.fields.map (Field.binding src)) [] := by
        rw [fields]; exact .nil
      simpa [result] using Yuta.Typing.Derivation.intro find atJ args
    rw [place,apps]
    exact eq.applyRelated env (fundamentalBody d closed wf ctor env)
  · intro agree θ env
    obtain ⟨P,p,_⟩ := fundamentalBody d closed wf typed env
    refine ⟨P,p,?_⟩
    obtain ⟨D,R,dom,_,cod,rfl⟩ := p.ofPi good.given (k := k) (b := m)
      (a := image θ (.fam src [])) (e := fun i => run (up (θ i)) B) (.eq fun i => runPi ..)
    intro x dx Q q
    have arg : Related s (image θ (.fam src [])) x := ⟨D,dom,dx⟩
    rw [show image θ (.fam src []) = (fun _ => .fam src []) by funext i; simp [image]] at arg
    obtain ⟨j,r,atJ,same⟩ := canonicalEnum ne find zero (fun r hr => (rows r hr).1) arg
    have rel := agree j r atJ θ env
    rw [place,apps,bindOpen] at rel
    obtain ⟨V,u,z⟩ := rel
    have e : Same x (image θ (.intro src j [])) := by
      exact same.trans (.eq fun i => by simp [image])
    have w := cod x Q q
    cases w.unique good.given (.step (Same.open _ e) u)
    exact Means.closed good.given w (Same.app (.refl _) e.symm) z

omit wf in
include fresh lookup params empty in
/-- For closed functions between enumerations there are only as many
comparisons as input constructors. No semantic assumptions on inputs. -/
theorem finiteIff {src : String} {input : Yuta.Typing.Decl}
    (ne : src ≠ Yuta.Typing.self) (find : s.find src = some input)
    (zero : input.params = 0)
    (rows : ∀ r ∈ input.shape.rows, r.fields = [] ∧ r.result = [])
    (typed : Yuta.Typing.Types s [] f (.pi k m (.fam src []) (.fam key []))) :
    OpenEq s [] (.pi k m (.fam src []) (.fam key [])) f h ↔
    ∀ j r, input.shape.rows[j]? = some r →
      Join (erase (.app f (.intro src j []))) (erase (.app h (.intro src j []))) := by
  rw [inputIff d closed .nil ne find zero rows typed]
  constructor
  · intro eq j r atJ
    let θ : Yuta.Admission.Many.Env Bool := fun _ => Expr.var
    have rel := eq j r atJ θ (by intro i b a; cases a)
    rw [show image θ (Yuta.Term.subst [.intro src j []] (.fam key [])) =
        (fun _ => Expr.fam key []) by funext i; simp [image,Yuta.Term.subst,mapVars]] at rel
    obtain ⟨_,_,_,same⟩ := canonicalEnum fresh lookup params empty rel
    have e := Join.trans (same false) (Join.symm (same true))
    simpa [sides,θ,idRun] using e
  · intro agree j r atJ c
    obtain ⟨fields,result⟩ := rows r (List.mem_of_getElem? atJ)
    have args : Yuta.Typing.Insts s [] [] (r.fields.map (Field.binding src)) [] := by
      rw [fields]; exact .nil
    have ctor : Yuta.Typing.Types s [] c (.fam src []) := by
      simpa [result,c] using Yuta.Typing.Derivation.intro find atJ args
    apply Yuta.Admission.Many.OpenTransparency.relatedOfErased d closed .nil _ (agree j r atJ)
    exact .app typed (.refl _) (.cons (by rw [runEmpty]; exact ctor) .nil)

#print axioms inputIff
#print axioms OpenEq.applyRelated
#print axioms ofPointwiseJoin
#print axioms canonicalEnum
#print axioms enumIff
#print axioms finiteIff
end PureYuta
