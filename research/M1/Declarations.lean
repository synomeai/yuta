import research.M1.Infer
namespace M1.Total
open UK2 UK3
variable {d e : Env} {g : Ctx}

structure Includes (d e : Env) : Prop where
  fam : ∀ k f, family d k = .ok f → family e k = .ok f
  glob : ∀ a ∈ d.globals, a ∈ e.globals

theorem Includes.judge (w : Includes d e) {t a} (j : Judges d g t a) : Judges e g t a := by
  induction j using Judges.rec
    (motive_2 := fun g s bs xs _ => Inst e g s bs xs)
    (motive_3 := fun g k m cs _ => Methods e g k m cs) with
  | var h => exact .var h
  | global h eq =>
    have mem := w.glob _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .global (List.mem_zipIdx_iff_getElem?.mpr hi) eq
  | univ => exact .univ
  | pi _ _ a b => exact .pi a b
  | sigma _ _ a b => exact .sigma a b
  | lam _ _ a b => exact .lam a b
  | app _ v _ a b => exact .app a v b
  | pack _ v _ a b => exact .pack a v b
  | split _ v _ _ a b c => exact .split a v b c
  | fam h _ a => exact .fam (w.fam _ _ h) a
  | intro h l _ a => exact .intro (w.fam _ _ h) l a
  | elim h l r _ _ v _ a b c => exact .elim (w.fam _ _ h) l r a b v c
  | conv _ v a => exact .conv a v
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | empty => exact .empty
  | branch h _ _ a b => exact .branch h a b

theorem Includes.args (w : Includes d e) {s bs xs} (a : Inst d g s bs xs) :
    Inst e g s bs xs := by
  induction bs generalizing s xs with
  | nil => cases a; exact .nil
  | cons _ _ ih => cases a with | cons j r => exact .cons (w.judge j) (ih r)

theorem closedType (sig : Signature d) {a} (h : TypeOf d [] a) : TypeOf d g a := by
  obtain ⟨l,j⟩ := h
  have z : Maps d Expr.var [] g := by simp [Maps]
  exact ⟨l,by simpa [runIdentity] using substitution sig j z⟩

theorem globalTypes (ok : d.audit true = .ok ()) : ∀ a ∈ d.globals, TypeOf d [] a.binding.ty := by
  obtain ⟨out,h⟩ := Delta.familyPrefix ok
  have aux : ∀ (xs : List Entry) (env : Env), forIn xs env Delta.extendOne = .ok out →
      env.families = d.families → xs.reverse ++ env.globals = d.globals →
      ∀ a ∈ xs, TypeOf d [] a.binding.ty := by
    intro xs
    induction xs with
    | nil => simp
    | cons e xs ih =>
      intro env h fams full a mem
      rw [List.forIn_cons,bindOK] at h
      obtain ⟨_,x,tail⟩ := h
      unfold Delta.extendOne at x
      cases src : e.source with
      | moduleInput | external => rw [src] at x; contradiction
      | definition body =>
        simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
        obtain ⟨_,check,eq⟩ := x
        cases eq
        obtain ⟨_,_,rfl⟩ := Delta.extendInfo check src
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at full
        rcases List.mem_cons.mp mem with rfl | m
        · have inc : Includes env d :=
            ⟨by simp [family,fams],fun z hz => by rw [← full]; simp [hz]⟩
          unfold Env.extend at check
          simp only [src] at check
          split at check
          · contradiction
          simp only [bindOK,pureOK] at check
          obtain ⟨_,j,l,v,_⟩ := check
          obtain ⟨i,u⟩ := discardOK.mp v
          exact ⟨i,inc.judge ((sound _ _ j).conv (level u))⟩
        · exact ih _ tail fams full _ m
  simpa using aux _ _ h rfl (by simp)


theorem older {k f} (reg : Registered d.families) (h : family d k = .ok f) :
    ∃ e, Includes e d ∧ IndexTyped e [] f.indices ∧
      ∀ r ∈ f.rows, RowTyped e k f r.result [] r.fields := by
  suffices aux : ∀ fs, Registered fs → List.lookup k fs = some (true,f) ∨
      List.lookup k fs = some (false,f) →
      ∃ e : Env, e.globals = [] ∧ (∀ j z, e.families.lookup j = some z → fs.lookup j = some z) ∧
        IndexTyped e [] f.indices ∧ ∀ r ∈ f.rows, RowTyped e k f r.result [] r.fields by
    unfold family at h
    split at h
    · rename_i b _ l
      cases h
      obtain ⟨e,a,c,i,r⟩ := aux _ reg (by cases b <;> simp [l])
      refine ⟨e,⟨?_,by simp [a]⟩,i,r⟩
      intro j u w
      unfold family at *
      split at w
      · rename_i t
        rw [c _ _ t]; exact w
      · contradiction
    · contradiction
  intro fs
  induction fs with
  | nil => simp
  | cons z fs ih =>
    obtain ⟨key,b,t⟩ := z
    intro r l
    obtain ⟨reg,free,e,fe,ge,idx,rows⟩ := r
    have keep : ∀ j v, fs.lookup j = some v → ((key,b,t)::fs).lookup j = some v := by
      intro j v eq
      have ne : j ≠ key := by rintro rfl; rw [free] at eq; contradiction
      simp [List.lookup_cons,show (j == key) = false by simp [ne],eq]
    by_cases eq : k = key
    · subst key
      have ef : t = f := by simp at l; rcases l with h|h <;> exact h.2
      subst t
      exact ⟨e,ge,fe.symm ▸ keep,idx,rows⟩
    · simp [List.lookup_cons,show (k == key) = false by simp [eq]] at l
      obtain ⟨a,v,w,i,j⟩ := ih reg l
      exact ⟨a,v,fun _ _ p => keep _ _ (w _ _ p),i,j⟩

theorem more {s : Sub} {h : Ctx} {x : Expr} {b : Binder}
    (w : Maps d s g h) (j : Judges d h x (run s b.ty)) :
    Maps d (snoc s x) (b::g) h := by
  intro i a u
  cases i with
  | zero =>
    simp at u; subst a
    rw [snocLift]; exact j
  | succ i =>
    rw [← lift_add (i+1) 1,snocLift]; exact w i a u

theorem appendMap {ys h x} {b : Binder}
    (w : Maps d (plug ys) g h) (j : Judges d h x (UK2.subst ys b.ty)) :
    Maps d (plug (x::ys)) (b::g) h := by
  rw [← plugSnoc]
  exact more w (by rw [runPlug]; exact j)

theorem instMap {ys h bs xs} (w : Maps d (plug ys) g h) (j : Inst d h ys bs xs) :
    Maps d (plug (xs.reverse ++ ys)) (bs.reverse ++ g) h := by
  induction bs generalizing ys g xs with
  | nil => cases j; exact w
  | cons b bs ih =>
    cases j with
    | cons a r =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (appendMap w a) r

theorem replaceArgs (sig : Signature d) {s h seen bs xs} (w : Maps d s g h)
    (j : Inst d g seen bs xs) :
    Inst d h (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a r =>
      have l := substitution sig a w
      rw [runSub] at l
      exact .cons l (ih r)

theorem atIndices (sig : Signature d) {k f s h xs} (u : family d k = .ok f)
    (w : Maps d s g h) (j : Inst d g [] (f.indices.map Binder.index) xs) :
    Inst d h [] (f.indices.map Binder.index) (xs.map (run s)) := by
  have l := replaceArgs sig w j
  simp only [List.length_nil,raises,sig.indices _ _ u] at l
  exact l

def Typed (d : Env) : Ctx → Ctx → Prop
  | _,[] => True
  | g,b::bs => Judges d g b.ty (.univ 0) ∧ Typed d (b::g) bs

theorem typedIndices (w : Includes e d) {as} (i : IndexTyped e g as) :
    Typed d g (as.map Binder.index) := by
  induction as generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨w.judge i.1,ih i.2⟩

theorem typedFields (w : Includes e d) {k f fs xs} (u : family d k = .ok f)
    (i : RowTyped e k f xs g fs) :
    Typed d g (fs.map (Field.binding k)) ∧
      Inst d ((fs.map (Field.binding k)).reverse ++ g) [] (f.indices.map Binder.index) xs := by
  induction fs generalizing g with
  | nil => exact ⟨trivial,w.args i⟩
  | cons a fs ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Typed]
    cases a with
    | stored b => exact ⟨⟨w.judge i.1,(ih i.2).1⟩,(ih i.2).2⟩
    | child b ix => exact ⟨⟨.fam u (w.args i.1),(ih i.2).1⟩,(ih i.2).2⟩

theorem typedTel (sig : Signature d) {h ys bs} (i : Typed d g bs) (w : Maps d (plug ys) g h) :
    Telescope d h ys bs := by
  induction bs generalizing g ys with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨⟨0,by simpa [runPlug] using substitution sig i.1 w⟩,fun _ j => ih i.2 (appendMap w j)⟩

theorem useTele {seen bs xs k a t} (u : Inst d g seen bs xs)
    (j : Judges d g t (UK2.subst seen (tele k bs a))) :
    Judges d g (apps t xs) (UK2.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs t with
  | nil => cases u; exact j
  | cons b bs ih =>
    cases u with
    | @cons _ x _ _ _ _ head tail =>
      rw [← runPlug,show tele k (b::bs) a = .pi k b.mode b.ty (tele k bs a) from rfl,
        runPi,runPlug] at j
      have next := Judges.app j .refl (x := x) (.cons (by simpa using head) .nil)
      rw [openOne] at next
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail next

theorem useMotive {k f m l ix x} (j : Judges d g m (motiveTy k f l))
    (i : Inst d g [] (f.indices.map Binder.index) ix) (z : Judges d g x (.fam k ix)) :
    Judges d g (apps m (ix ++ [x])) (.univ l) := by
  have eq : motiveTy k f l = tele .many (f.indices.map Binder.index)
      (.pi .many .index (.fam k ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) := by
    simp [motiveTy,tele,List.foldr_map,Binder.index]
  rw [eq] at j
  have p := useTele (k := .many) (a := .pi .many .index
    (.fam k ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) (t := m) i
    (by rw [runEmpty]; exact j)
  rw [List.append_nil,← runPlug,runPi,runFam,runUniv,runPlug,
    indexVars ix _ (by simpa using instLength i)] at p
  have t := Judges.app p .refl (x := x) (.cons (by simpa using z) .nil)
  simpa [apps,← runPlug] using t

theorem closeTele {bs a} (k : YutaUsage.Calls) (i : Typed d g bs)
    (j : TypeOf d (bs.reverse ++ g) a) : TypeOf d g (tele k bs a) := by
  induction bs generalizing g with
  | nil => exact j
  | cons b bs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at j
    obtain ⟨_,u⟩ := ih i.2 j
    exact ⟨_,.pi i.1 u⟩

end M1.Total
