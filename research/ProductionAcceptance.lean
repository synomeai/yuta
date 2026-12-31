import research.AdmissionPreservation
import research.SharedDeclarations

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Mode Fits Q rank)
variable {d : Env} {g : Ctx} {a t : Expr} {u : Uses}

/-! ## The production checker

`Request.check` stops at fixed bounds and records less. What it does accept is
admitted by the declarative judgment, and `accept` accepts it. -/

theorem Grounds.audited (ok : d.audit true = .ok ()) : Grounds d := by
  refine ⟨Ready.legacy ok,Delta.fold (d := d) (Delta.familyPrefix ok)
    (fun es _ => (es.map Entry.name).Nodup) .nil ?_⟩
  intro es ds e body prev _ _ fresh _ _ _
  exact List.nodup_cons.mpr ⟨fun m => by
    obtain ⟨a,m,h⟩ := List.mem_map.mp m
    exact fresh a m h, prev⟩

theorem checkedRequest {q : Request} (ok : q.check d t = .ok ()) : RequestOK d q t := by
  obtain ⟨form,p,_,run,_,_,b⟩ := accepted ok
  obtain ⟨audit,wf⟩ := checkedForm ok
  have v := Grounds.audited audit
  have j := checkedType ok
  unfold Request.form at form
  simp only [bindOK] at form
  obtain ⟨_,_,g,loop,last⟩ := form
  obtain ⟨eq,marks⟩ := formLoop (P := fun g => ∀ b ∈ g, Share d.data b ∧ Evident d.data b.ty)
    (by
      intro b g r z old
      simp only [bindOK,pureOK,discardOK] at z
      obtain ⟨_,i,_,_,_,s,rfl⟩ := z
      exact ⟨List.forall_mem_cons.mpr ⟨⟨validated s,inferEvident d _ i⟩,old⟩,rfl⟩) (by simp) loop
  rw [List.append_nil,List.reverse_reverse] at eq
  subst g
  simp only [discardOK] at last
  obtain ⟨_,goal,_,sort⟩ := last
  have ty := (Yuta.Metatheory.sound d _ goal).conv (level sort)
  obtain ⟨z,pt,k⟩ := ((inferEvident d _ run).price v wf j).2 (counts d _ run)
  exact ⟨wf,⟨_,ty⟩,j,frameOf v wf marks,((inferEvident d _ goal).price v wf ty).1,z,pt,k.budget b⟩

/-! ### Families -/

private theorem small (v : Grounds d) (w : Formed d g) (j : Judges d g t (.univ 0))
    (e : Evident d.data t) : SmallType d g t := ⟨j,(e.price v w j).1⟩

variable {k : String} {f : Family} {b : Bool}

/-- What one pass of `registerFamily` over a field establishes. -/
private def FieldRead (d : Env) (k : String) (f : Family) (b : Bool) (g : Ctx) : Field → Prop
  | .stored x => Judges d g x.ty (.univ 0) ∧ Evident d.data x.ty ∧ Share d.data x
  | .child m ix => Inst d g [] (f.indices.map Binder.index) ix ∧ (∀ x ∈ ix, Evident d.data x) ∧
      (b = true ∨ Share d.data ⟨m,.fam k ix⟩)

private theorem fieldsRead (fresh : d.families.lookup k = none) (v : Grounds (header d k f))
    {fn : Field → Ctx → E (ForInStep Ctx)}
    (step : ∀ {a g r}, fn a g = .ok r → FieldRead d k f b g a ∧ r = .yield (a.binding k::g))
    {result fs out} (safe : b = true → ∀ x, Field.stored x ∈ fs → x.mode ≠ .index →
      ∃ a, compute x.ty = .ok a ∧ shareShape d.data a = true)
    (w : Formed (header d k f) g) (ok : forIn fs g fn = .ok out)
    (last : Inst d out [] (f.indices.map Binder.index) result) (le : ∀ x ∈ result, Evident d.data x) :
    RowOK (header d k f) k b result g fs := by
  have inc : Includes d (header d k f) := headerIncludes fresh
  have self := headerLookup d k f
  induction fs generalizing g with
  | nil =>
    simp only [List.forIn_nil,pureOK] at ok; subst ok
    exact ⟨freshArgs fresh last,small v w (.fam self (inc.args last)) (.fam le)⟩
  | cons x fs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,s,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step s
    have more := fun h y m => safe h y (List.mem_cons_of_mem _ m)
    cases x with
    | stored y =>
      obtain ⟨j,e,s⟩ := p
      have j' := inc.judge j
      refine ⟨⟨noForward fresh j,shareAt s v w ⟨_,j'⟩,fun h paid => ?_⟩,small v w j' e,
        ih more (.cons w j') tail⟩
      obtain ⟨n,run,sh⟩ := safe h y (List.mem_cons_self ..) paid
      obtain ⟨red,z⟩ := Compute.correct run
      exact ⟨n,⟨w,⟨_,j'⟩,red,stableOfSettled z⟩,(shareShape_iff _ _).mp sh⟩
    | child m ix =>
      obtain ⟨j,e,s⟩ := p
      have j' : Judges (header d k f) g (.fam k ix) (.univ 0) := .fam self (inc.args j)
      exact ⟨⟨freshArgs fresh j,s.imp_right fun s => shareAt s v w ⟨_,j'⟩⟩,small v w j' (.fam e),
        ih more (.cons w j') tail⟩

private theorem registered {out : Env} (v : Foundation d) (no : d.globals = [])
    (sc : familyScoped k f = true) (safe : b = true → storedSafe d.data (f.rows.flatMap Row.fields) = .ok ())
    (ok : registerFamily d k f b = .ok out) : FamilyOK d k b f := by
  have typed := registerTyped no ok v.reg b
  obtain ⟨⟨_,fresh,e,fe,ge,ix,_⟩,_⟩ := typed
  unfold registerFamily at ok
  cases all : f.rows.all rowClosed <;> rw [all] at ok
  · contradiction
  cases dup : (d.families.lookup k).isSome <;>
    simp only [dup,Bool.false_eq_true,ite_true,ite_false] at ok
  case true => contradiction
  simp only [bindOK,pureOK] at ok
  obtain ⟨_,il,_,rl,_⟩ := ok
  have grounds : Grounds d := ⟨v.ready,by rw [no]; exact .nil⟩
  have indices : ∀ {xs g out}, Formed d g → forIn xs g (fun a (r : Ctx) => do
      Yuta.Term.same (← Yuta.Term.infer d limit false r a).ty (.univ 0)
      pure (ForInStep.yield (Binder.index a::r))) = .ok out → IndexOK d g xs := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => trivial
    | cons x xs ih =>
      intro g out w ok
      rw [List.forIn_cons,bindOK] at ok
      obtain ⟨_,s,tail⟩ := ok
      simp only [bindOK,pureOK] at s
      obtain ⟨_,i,_,eq,rfl⟩ := s
      have j := convert (Yuta.Metatheory.sound d _ i) eq
      exact ⟨small grounds w j (inferEvident d _ i),ih (.cons w j) tail⟩
  have io := indices .nil il
  have hs := headerSafe v no fresh sc (indexTyped io)
  have hg : Grounds (header d k f) := ⟨hs.ready,by
    change (d.globals.map Entry.name).Nodup; rw [no]; exact .nil⟩
  refine ⟨no,fresh,sc,io,?_⟩
  intro row mem
  refine rowLoop rl (fun r => r ∈ f.rows → RowOK (header d k f) k b r.result [] r.fields) ?_ row mem mem
  intro r i o hr
  simp only [bindOK,pureOK,discardOK] at hr
  obtain ⟨_,fl,_,⟨_,last⟩,rfl⟩ := hr
  refine ⟨(fun here => ?_),_,rfl⟩
  refine fieldsRead fresh hg ?_ ?_ .nil fl (arguments (Yuta.Metatheory.sound d _) last)
    (argumentsEvident (fun h => inferEvident d _ h) last)
  · intro x g r z
    cases x <;> simp only [bindOK,pureOK,discardOK] at z
    · obtain ⟨_,i,_,e,_,s,rfl⟩ := z
      exact ⟨⟨convert (Yuta.Metatheory.sound d _ i) e,inferEvident d _ i,validated s⟩,rfl⟩
    · obtain ⟨_,⟨_,i⟩,_,s,rfl⟩ := z
      refine ⟨⟨arguments (Yuta.Metatheory.sound d _) i,argumentsEvident (fun h => inferEvident d _ h) i,?_⟩,rfl⟩
      cases b with
      | true => exact .inl rfl
      | false => exact .inr (validated s)
  · intro h x m paid
    exact storedEvidence (safe h) (List.mem_flatMap.mpr ⟨r,here,m⟩) paid

theorem auditFamilies (ok : d.audit true = .ok ()) :
    Families d.families ∧ d.data = dataFor d.families := by
  refine (auditFold ok (fun e => Families e.families ∧ e.data = dataFor e.families)
    ⟨trivial,rfl⟩ ?_).1
  rintro e k b f out no ⟨old,data⟩ sc safe run
  have here : e = prefixEnv e.families := by cases e; simp_all [prefixEnv]
  have v : Foundation e := here ▸ old.foundation
  have fam := registered v no sc safe run
  exact ⟨⟨old,here ▸ fam⟩,by cases b <;> simp [dataFor,data]⟩

/-! ### Definitions -/

private theorem auditDeclared (ok : d.audit true = .ok ()) : ∀ a ∈ d.globals, Declared d.data a := by
  refine Delta.fold (d := d) (Delta.familyPrefix ok)
    (fun es _ => ∀ a ∈ es, Declared d.data a) (by simp) ?_
  intro es ds e body prev _ check _ _ _ _
  exact List.forall_mem_cons.mpr ⟨extendDeclared (d := {d with globals := es}) check,prev⟩

/-- One more definition, from the declarative judgments alone. -/
theorem Entries.define {fs : Typing.Ordered.Entries} {es : List Entry} {e : Entry} {body : Expr} (old : Entries fs es)
    (fresh : Yuta.Metatheory.Delta.Fresh es e.name) (fix : fixedAt 0 e.binding.ty = true)
    (src : e.source = .definition body) (ty : TypeOf (prefixEnv fs es) [] e.binding.ty)
    (j : Judges (prefixEnv fs es) [] body e.binding.ty)
    (use : ∃ u, Spends (prefixEnv fs es) [] body u ∧ CapturesOnlyReusable es u)
    (m : Declared (dataFor fs) e) : Entries fs (e::es) := by
  have v : Grounds (prefixEnv fs es) := Built.grounds ⟨rfl,old⟩
  obtain ⟨u,s,cap⟩ := use
  obtain ⟨z,p,k⟩ := ((m.body _ src).price v .nil j).2 s
  refine ⟨old,fresh,fix,ty,shareAt m.binding v .nil ty,
    (m.type.price v .nil ty.choose_spec).1,body,src,j,z,p,?_⟩
  intro i used
  have h := cap i (fun zero => used (by
    have := (k i.val 0).2 (by rw [zero]; decide)
    rw [this,zero]))
  exact ⟨h.1,Usage.fits k i.val h.2⟩

private theorem entriesOf {fs : Typing.Ordered.Entries} {es : List Entry} (fam : Families fs)
    (defs : Definitions (prefixEnv fs) es) (fix : ∀ e ∈ es, fixedAt 0 e.binding.ty = true)
    (marks : ∀ e ∈ es, Declared (dataFor fs) e) : Entries fs es := by
  induction defs with
  | empty => exact fam
  | @define es e body _ fresh src ty j _ use ih =>
    exact (ih (fun x m => fix x (List.mem_cons_of_mem _ m)) fun x m => marks x (List.mem_cons_of_mem _ m)).define
      fresh (fix e (List.mem_cons_self ..)) src ty j use (marks e (List.mem_cons_self ..))

/-- The bounded audit is sound for the unbounded one. -/
theorem auditBuilt (ok : d.audit true = .ok ()) : Built d := by
  obtain ⟨fam,data⟩ := auditFamilies ok
  refine ⟨data,entriesOf fam ?_ ?_ ?_⟩
  · have := auditDefinitions ok
    simpa only [prefixEnv,← data] using this
  · exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).1
  · rw [← data]; exact auditDeclared ok

/-- Whatever the production checker accepts, the total checker accepts. The
converse fails for every fixed bound: `productionGap`. -/
theorem production {q : Request} (ok : q.check d t = .ok ()) : accepts d q t = true :=
  (accepts_iff ..).mpr ⟨auditBuilt (checkedAudit ok),checkedRequest ok⟩

/-- So a reduct of what production accepts is accepted, without running it again. -/
theorem productionReduct {q : Request} {r} (ok : q.check d t = .ok ()) (p : Star t r) :
    accepts d q r = true := readmission (production ok) p

#print axioms auditBuilt
#print axioms production
#print axioms productionReduct
end Yuta.Decision.Total
