import research.CheckerTotalRealize

namespace M1.Total
open UK2 UK3

/-- Evidence needed to check the next declaration. No audit result is assumed. -/
structure Foundation (d : Env) : Prop where
  scopeOK : d.scoped = true
  reg : Registered d.families
  names : UniqueNames d.globals
  globals : ∀ e ∈ d.globals, TypeOf d [] e.binding.ty
  closed : Delta.Closed (definitions d)
  images : Delta.Images d (definitions d)

variable {d : Env}

private theorem cleanArgs {g bs xs seen} (no : d.globals = []) (ds : Delta.Table)
    (a : Inst d g seen bs xs) : xs.map (expand ds) = xs := by
  induction bs generalizing seen xs with
  | nil => cases a; rfl
  | cons _ _ ih =>
    cases a with
    | cons j r => rw [List.map_cons,Delta.noGlobals j no,ih r]

private theorem cleanMember {fs} (reg : Registered fs) {k b f}
    (mem : (k,b,f) ∈ fs) (ds : Delta.Table) : Delta.cleanFamily ds k f := by
  induction fs with
  | nil => contradiction
  | cons z fs ih =>
    obtain ⟨key,q,F⟩ := z
    obtain ⟨old,_,e,_,no,i,rows⟩ := reg
    rcases List.mem_cons.mp mem with eq|m
    · cases eq
      constructor
      · suffices ∀ {g as}, IndexTyped e g as → as.map (expand ds) = as from this i
        intro g as h
        induction as generalizing g with
        | nil => rfl
        | cons a as rec => rw [List.map_cons,Delta.noGlobals h.1 no,rec h.2]
      · intro r member
        suffices ∀ {g fields}, RowTyped e k f r.result g fields →
            Delta.cleanRow ds k ⟨fields,r.result⟩ from this (rows r member)
        intro g fields h
        induction fields generalizing g with
        | nil => exact ⟨by simp,cleanArgs no ds h⟩
        | cons a as rec =>
          cases a with
          | stored b =>
            have t := rec h.2
            exact ⟨List.forall_mem_cons.mpr ⟨Delta.noGlobals h.1 no ds,t.1⟩,t.2⟩
          | child m ix =>
            have t := rec h.2
            refine ⟨List.forall_mem_cons.mpr ⟨?_,t.1⟩,t.2⟩
            simp [Field.binding,expand,cleanArgs no ds h.1]
    · exact ih old m

theorem Foundation.erased (v : Foundation d) : Env.scoped {d with globals := []} = true := by
  simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp v.scopeOK).2

theorem Foundation.translate (v : Foundation d) {g t a} (j : Judges d g t a) :
    Judges {d with globals := []} (g.map (Delta.onBinding (definitions d))) (expanded d t) (expanded d a) := by
  apply Delta.translate v.closed v.images (signature v.erased) _ j
  intro k f h
  unfold family at h
  split at h
  · rename_i b _ pair
    cases h
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
    apply cleanMember v.reg (b := b)
    rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  · contradiction

theorem Foundation.expandedSN (v : Foundation d) {g t a}
    (w : Formed d g) (j : Judges d g t a) : SN (expanded d t) := by
  have ctx : Formed {d with globals := []} (g.map (Delta.onBinding (definitions d))) := by
    clear j
    induction w with
    | nil => exact .nil
    | cons _ p ih =>
      have h := v.translate p
      simp only [expanded,expand] at h
      exact .cons ih h
  have ad : Adequate {d with globals := []} (model d.families) :=
    adequate v.reg ((Bool.and_eq_true _ _ |>.mp v.scopeOK).2) rfl (modelGood _) fun _ h => ⟨h,rfl,rfl⟩
  exact strongOver (modelGood _) (signature v.erased) rfl ad (rowScopes v.erased) ctx (v.translate j)

theorem Foundation.ready (v : Foundation d) : Ready d := by
  refine ⟨⟨v.scopeOK,v.names,?_⟩,schemaOf v.scopeOK v.reg v.globals⟩
  intro g t a w j
  exact SN.reflect (expand (definitions d)) (Red.expand v.closed) (v.expandedSN w j)

theorem ofRegistry (no : d.globals = []) (reg : Registered d.families)
    (sc : d.scoped = true) : Foundation d :=
  ⟨sc,reg,by simp [UniqueNames,no],by simp [no],
    by simp [Delta.Closed,definitions,no],by simp [Delta.Images,no]⟩

theorem start : Foundation {} := ofRegistry rfl trivial rfl

def pushGlobal (d : Env) (e : Entry) := {d with globals := e::d.globals}

theorem globalStep (v : Foundation d) {e : Entry} {t} (src : e.source = .definition t)
    (fresh : Delta.Fresh d.globals e.name) (fix : fixedAt 0 e.binding.ty = true)
    (ty : TypeOf d [] e.binding.ty) (j : Judges d [] t e.binding.ty) :
    Foundation (pushGlobal d e) := by
  have inc : Includes d (pushGlobal d e) := ⟨fun _ _ h => h,fun _ h => List.mem_cons_of_mem _ h⟩
  have eq : definitions (pushGlobal d e) = (e.name,expanded d t)::definitions d := by
    simp [pushGlobal,definitions,List.foldl_append,src,expanded]
  refine ⟨?_,v.reg,?_,?_,?_,?_⟩
  · simpa [Env.scoped,pushGlobal,fix] using v.scopeOK
  · intro a x b y z
    rcases List.mem_cons.mp x with rfl|ha <;> rcases List.mem_cons.mp y with rfl|hb
    · rfl
    · exact (fresh _ hb z.symm).elim
    · exact (fresh _ ha z).elim
    · exact v.names _ ha _ hb z
  · intro a ha
    have u : TypeOf d [] a.binding.ty := (List.mem_cons.mp ha).elim (by rintro rfl; exact ty) (v.globals a)
    exact ⟨_,inc.judge u.choose_spec⟩
  · rw [eq]
    intro key a l s
    rw [List.lookup_cons] at l
    split at l
    · cases l; exact Delta.bound (v.translate j) s
    · exact v.closed _ _ l s
  · rw [eq]
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · rw [Delta.unaffected ty.choose_spec fresh]
      simp only [expand,List.lookup_cons,beq_self_eq_true,Option.getD_some]
      exact v.translate j
    · rw [Delta.unaffected (v.globals a old).choose_spec fresh]
      have ne := fresh _ old
      simpa [pushGlobal,expand,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using v.images a old

#print axioms Foundation.ready
#print axioms globalStep
end M1.Total
