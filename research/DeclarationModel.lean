import research.OrderedDeclarations

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! An ordered UK3 signature interpreted by the parameterized semantics.
The empty name is reserved for the family under construction in Yuta.Typing. -/
namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

variable {fs : Entries} {T : Table} {k : String} {f : Family} {b : Bool}
  {A : Expr} {P : Pred} {S S' : Nat → Pred} {ok ok' : Nat → Prop}

theorem indexKnown {xs} (h : (model fs).index k xs) : (model fs).known k := by
  induction fs with
  | nil => exact h.elim
  | cons a fs ih =>
    obtain ⟨l,c,g⟩ := a
    by_cases e : k = l
    · exact .inl e
    · exact .inr (ih (by simpa [model,e] using h))

/-- A family is read in the smaller environment available at its declaration. -/
structure Entry (M : Model) (T : Table) (k : String) (f : Family) (N : Model) : Prop where
  found : T.find k = some (decl k f)
  name : k ≠ self
  spec : FamilyOK M k f N
  lift : ∀ A P, Yuta.Metatheory.Small N A P → Yuta.Typing.Small T A P

variable {M N : Model}

theorem Entry.tame (e : Entry M T k f N) : Yuta.Typing.Tame (Yuta.Metatheory.Small N) :=
  ⟨fun h => h.join e.spec.good,fun h => h.unique e.spec.good,(Yuta.Metatheory.smallTame e.spec.good).candidate⟩

theorem fineZero (I : ReadingOf Expr) (f : Family) : Fine 0 I f [] = Args I [] (f.indices.map Binder.index) := by
  funext xs
  simp [Fine,show Meet [] [] from .nil]

theorem Entry.frame (e : Entry M T k f N) : Frame 0 (Yuta.Metatheory.Small N) k f [] := by
  have fine : Fine 0 (Yuta.Metatheory.Small N) f [] = M.index k := by
    rw [e.spec.index,fineZero]
  refine ⟨rfl,e.spec.tel,fun r hr => ?_⟩
  rw [Data.zero,← e.spec.data,fine]
  exact e.spec.rows r hr

theorem Entry.embed (e : Entry M T k f N) (h : Yuta.Metatheory.Small N A P) :
    Yuta.Typing.Interp T {} S ok A P :=
  (e.lift _ _ h).mono (fun _ x => (Nat.not_lt_zero _ x).elim) noneValid

theorem Entry.read (e : Entry M T k f N) {xs} (i : M.index k xs) :
    Yuta.Typing.Interp T {} S ok (.fam k xs) (M.data k xs) := by
  rw [e.spec.data,← Data.zero]
  apply Yuta.Typing.Interp.fam (Yuta.Metatheory.Small N) e.found e.name e.tame
  · exact fun _ _ h => e.embed h
  · rw [e.spec.index] at i
    exact ⟨[],e.frame,.nil,i⟩

def Matches (fs : Entries) (T : Table) (M : Model := model fs) : Prop :=
  ∀ k b f, fs.lookup k = some (b,f) → Entry M T k f (model (prior fs k))

theorem forward (m : Matches fs T) {kn} (h : Yuta.Metatheory.Interp (model fs) S ok kn A P)
    (w : ∀ n, ok n → ok' n ∧ S n = S' n) : Yuta.Typing.Interp T {} S' ok' A P := by
  refine ReadsType.mapFamilies h w (fun _ _ a => a) ?_
  intro I key xs Q rule _ _
  cases rule with
  | known _ i =>
    obtain ⟨⟨c,g⟩,z⟩ := Option.ne_none_iff_exists'.mp (knownLookup (indexKnown i))
    exact (m _ c g z).read i

theorem backward (m : Matches fs (table fs)) {kn : String → Prop}
    (all : ∀ k, (model fs).known k → kn k) (h : Yuta.Typing.Interp (table fs) {} S ok A P)
    (w : ∀ n, ok n → ok' n ∧ S n = S' n) : Yuta.Metatheory.Interp (model fs) S' ok' kn A P := by
  refine ReadsType.mapFamilies h w (fun _ _ a => a) ?_
  intro I key xs Q rule d _
  have src : Yuta.Typing.Interp (table fs) {} S ok (.fam key xs) Q := .read I rule d
  cases rule with
  | hole v => exact v.elim
  | declared a ne c s =>
    rw [find] at a
    obtain ⟨⟨b,f⟩,z,rfl⟩ := Option.map_eq_some_iff.mp a
    have e := m key b f z
    obtain ⟨ps,F,g⟩ := s
    have len : ps.length = 0 := F.1
    cases List.eq_nil_of_length_eq_zero len
    have i : (model fs).index key xs := by
      rw [e.spec.index]
      have args : Args I [] (f.indices.map Binder.index) xs := g.2
      exact Telescope.Args.lower args e.spec.tel fun p q =>
        Yuta.Typing.Interp.unique noHole (d _ _ p) (e.embed q)
    rw [Yuta.Typing.Interp.unique noHole src (e.read i)]
    exact Yuta.Metatheory.Interp.fam (all _ e.spec.known) i

/-- The universe predicates need agree only where the level guard permits them.
The old name filter may be wider than the registered names, as in Means. -/
theorem interp (m : Matches fs (table fs)) {kn : String → Prop}
    (all : ∀ k, (model fs).known k → kn k) (agree : ∀ n, ok n → S n = S' n) :
    Yuta.Metatheory.Interp (model fs) S ok kn = Yuta.Typing.Interp (table fs) {} S' ok := by
  funext t Q
  exact propext ⟨fun h => forward m h (fun k l => ⟨l,agree k l⟩),
    fun h => backward m all h (fun k l => ⟨l,(agree k l).symm⟩)⟩

theorem levels (m : Matches fs (table fs)) (n : Nat) :
    Yuta.Metatheory.Level (model fs) n = Yuta.Typing.Level (table fs) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    funext t
    apply propext
    rw [Yuta.Metatheory.levelIff,Yuta.Typing.levelIff]
    rw [interp m (fun _ p => p) ih]

theorem means (m : Matches fs (table fs)) :
    Yuta.Metatheory.Means (model fs) = Yuta.Typing.Means (table fs) {} :=
  interp m (fun _ _ => trivial) (fun k _ => levels m k)

theorem small (m : Matches fs (table fs)) :
    Yuta.Metatheory.Small (model fs) = Yuta.Typing.Small (table fs) := by
  funext t Q
  exact propext ⟨fun h => forward m h (fun _ x => x.elim),
    fun h => backward m (fun _ p => p) h (fun _ x => (Nat.not_lt_zero _ x).elim)⟩

/-- Every declared ordered signature agrees with any table containing its
declarations. The ambient model may already contain later families. -/
theorem Matches.ofDeclared (ok : Declared (signature fs))
    (inc : ∀ k b f, fs.lookup k = some (b,f) → T.find k = some (decl k f))
    (ext : Extends M (model fs)) : Matches fs T M := by
  induction fs generalizing T M with
  | nil => intro k b f h; cases h
  | cons a fs ih =>
    obtain ⟨l,c,g⟩ := a
    generalize e : signature ((l,c,g)::fs) = s at ok
    cases ok with
    | nil | const => simp [signature,table,Sig.const] at e
    | @data d f prev fresh un sc params ix rows =>
      cases d
      simp [signature,table,Sig.data] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      have new : fs.lookup l = none := by
        simpa [find] using (show (table fs).find l = none from fresh.2.1)
      have tail (k) (ne : k ≠ l) : ((l,c,g)::fs).lookup k = fs.lookup k := by
        simp [List.lookup_cons,show (k == l) = false by simpa using ne]
      have sub : ∀ k b f, fs.lookup k = some (b,f) → T.find k = some (decl k f) := by
        intro k b f h
        have ne : k ≠ l := by rintro rfl; rw [new] at h; cases h
        exact inc k b f ((tail k ne).trans h)
      have older : Extends M (model fs) := by
        intro k h
        have ne : k ≠ l := by rintro rfl; exact knownLookup h new
        simpa [model,ne] using ext k (.inr h)
      intro k b f h
      have found := inc _ _ _ h
      by_cases ne : k = l
      · subst k
        obtain ⟨rfl,rfl⟩ : c = b ∧ g = f := by simpa using h
        simp only [prior,ite_true]
        have earlier : Matches fs (table fs) :=
          ih prev (fun k b f z => by rw [find,z]; rfl) (fun _ p => ⟨p,rfl,rfl⟩)
        have frame : Frame 0 (Yuta.Metatheory.Small (model fs)) l g [] := by
          rw [small earlier]
          exact frameOf (f' := decl l g) (Yuta.Typing.adequate prev (fun _ _ x => x))
            un sc params ix rows noHole .nil
        obtain ⟨kn,data,index⟩ := ext l (.inl rfl)
        simp only [model,ite_true] at data index
        refine ⟨found,fresh.1,⟨modelGood _,older,kn,data.symm,index.symm,frame.2.1,?_⟩,
          fun _ _ a => forward (ih prev sub (fun _ p => ⟨p,rfl,rfl⟩)) a (fun _ x => x.elim)⟩
        intro r hr
        rw [← data,← index]
        simpa [Data.zero,fineZero] using frame.2.2 r hr
      · rw [prior,ite_eq_right ne]
        exact ih prev sub older k b f ((tail k ne).symm.trans h)

theorem audited {d : Yuta.Term.Env} {closed} (ok : d.audit closed = .ok ())
    (fresh : d.families.lookup self = none) : Matches d.families (table d.families) :=
  Matches.ofDeclared (auditDeclared ok fresh) (fun k b f z => by rw [find,z]; rfl)
    (fun _ p => ⟨p,rfl,rfl⟩)

theorem valid (m : Matches fs (table fs)) :
    Yuta.Metatheory.Valid (model fs) = Yuta.Typing.Valid (table fs) {} :=
  congrArg Logical.Unary (means m)

theorem auditMeans {d : Yuta.Term.Env} {closed} (ok : d.audit closed = .ok ())
    (fresh : d.families.lookup self = none) :
    Yuta.Metatheory.Means (model d.families) = Yuta.Typing.Means (table d.families) {} :=
  means (audited ok fresh)

/-- For Param typing, recover the old semantic conclusion directly from the
parameterized fundamental theorem, including open substitutions. -/
theorem fundamental (m : Matches fs (table fs)) {d g t a}
    (ad : Yuta.Typing.Adequate d (table fs)) (j : Types d g t a) :
    ∀ s, Yuta.Metatheory.Valid (model fs) s g → ∃ P, Yuta.Metatheory.Means (model fs) (run s a) P ∧ P (run s t) := by
  rw [valid m,means m]
  exact Yuta.Typing.fundamental noHole ad j

/-- The UK3 typing premises and semantic conclusion, via Param alone. -/
theorem auditFundamental {d : Env} {closed g t a} (ok : d.audit closed = .ok ())
    (fresh : d.families.lookup self = none) (j : TypesWith Listed (asSig {d with globals := []}) g t a) :
    ∀ s, Yuta.Metatheory.Valid (model d.families) s g →
      ∃ P, Yuta.Metatheory.Means (model d.families) (run s a) P ∧ P (run s t) :=
  fundamental (audited ok fresh) (Yuta.Typing.adequate (auditDeclared ok fresh) (fun _ _ x => x))
    (types (d := {d with globals := []}) rfl j)

/-- The identity translation cannot use the name reserved for a hole. -/
theorem reserved :
    let fs : Entries := [(self,false,⟨[],[]⟩)]
    Registered fs ∧ fs.all (fun x => familyScoped x.1 x.2.2) = true ∧
      Yuta.Metatheory.Means (model fs) ≠ Yuta.Typing.Means (table fs) {} := by
  intro fs
  refine ⟨⟨trivial,rfl,trivial,by simp⟩,by simp [fs,familyScoped,Yuta.Term.motiveTy,fixedAt,mapVars,scopedTel],?_⟩
  intro eq
  have old : Yuta.Metatheory.Means (model fs) (.fam self []) ((model fs).data self []) :=
    Yuta.Metatheory.Interp.fam trivial (by simp [fs,model]; exact .nil)
  rw [eq] at old
  obtain ⟨_,_,_,bad⟩ := Yuta.Typing.Interp.ofHole noHole old
  exact bad.elim

#print axioms audited
#print axioms means
#print axioms auditFundamental
#print axioms reserved
end Yuta.Typing.Ordered
