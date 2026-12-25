import research.UK3.Spine
namespace UK3
open UK2 Expr
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

def RowScopes (d : Env) := ∀ key f, family d key = .ok f →
  ∀ row ∈ f.rows, LocalFields key 0 row.fields ∧ rowClosed row = true

theorem selected {cs : Cases} (ok : Methods d g key m cs) {row j bits arm}
    (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope key row bits m = .ok s ∧ Judges d g arm (s.expected key j row m) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch scope term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact ⟨_,scope,term⟩
      · exact ih rest tail

theorem zipAt {α β : Type} {xs : List α} {ys : List β} {x y} {i : Nat}
    (a : xs[i]? = some x) (b : ys[i]? = some y) : (xs.zip ys)[i]? = some (x,y) := by
  induction xs generalizing i ys with
  | nil => simp at a
  | cons _ _ ih =>
    cases ys with
    | nil => simp at b
    | cons _ _ =>
      cases i with
      | zero => simp_all
      | succ i => exact ih (by simpa using a) (by simpa using b)

theorem convertedArgs {n xs ys} (h : List.mapM (norm n) xs = .ok ys) {a b : Expr}
    (eq : Converts a b) : Converts (apps a xs) (apps b ys) := by
  induction xs generalizing ys a b with
  | nil => simp only [List.mapM_nil,pureOK] at h; subst ys; exact eq
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [bindOK,pureOK] at h
    obtain ⟨_,v,_,tail,rfl⟩ := h
    exact ih tail (.app eq (.reduced v))

theorem indicesNorm {n key xs ys}
    (h : norm n (.fam key xs) = .ok (.fam key ys)) :
    ∃ k, List.mapM (norm k) xs = .ok ys := by
  cases n with
  | zero => rw [norm] at h; contradiction
  | succ n =>
    rw [norm] at h
    simp only [step,bindOK,pureOK] at h
    obtain ⟨_,a,_,rfl,e⟩ := h
    simp [Pure.pure,Except.pure] at e
    subst ys
    exact ⟨n,a⟩

theorem introInfo {n live j xs f a} (found : family d key = .ok f)
    (h : infer d n live g (.intro key j xs) = .ok a) :
    ∃ row, f.rows[j]? = some row ∧ Inst d g [] (row.fields.map (Field.binding key)) xs ∧
      a.ty = .fam key (row.result.map (UK2.subst xs.reverse)) := by
  cases n with
  | zero => rw [infer] at h; contradiction
  | succ n =>
    simp only [infer,bindOK,checkArgs] at h
    obtain ⟨_,eq,h⟩ := h
    rw [found] at eq
    cases eq
    split at h
    · rename_i tag
      rw [bindOK] at h
      obtain ⟨_,args,h⟩ := h
      cases h
      exact ⟨_,tag,arguments (sound d n) args,rfl⟩
    · contradiction

theorem iotaTyped (sc : RowScopes d) {j xs f a live n ix u}
    (el : Elimination d g key p m bs f)
    (subj : infer d n live g (.intro key j xs) = .ok a)
    (ty : norm 96 a.ty = .ok (.fam key ix))
    (red : step (.elim key p m bs (.intro key j xs)) = some u) :
    Judges d g u (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨row,tag,args,eq⟩ := introInfo el.found subj
  have idx := List.getElem?_eq_some_iff.mp tag
  have ja : j < bs.length := by rw [el.arms]; exact idx.choose
  have jr : j < p.length := by rw [el.routes]; exact idx.choose
  have arm := List.getElem?_eq_getElem ja
  have route := List.getElem?_eq_getElem jr
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨s,scope,fn⟩ := selected el.methods (List.mem_of_getElem? (zipAt z (zipAt route arm)))
  obtain ⟨fields,closed⟩ := sc _ _ el.found row (List.mem_of_getElem? tag)
  have term := applyArm el scope fields closed args fn
  have len : p[j].length = xs.length := by
    unfold branchScope at scope
    rw [bindOK] at scope
    obtain ⟨_,_,h⟩ := scope
    simp only at h
    split at h
    · rename_i guard
      simp at guard
      exact guard.1.1.trans (by simpa using (instLength args).symm)
    · contradiction
  rw [dispatch arm route len] at red
  cases red
  rw [eq] at ty
  obtain ⟨_,normal⟩ := indicesNorm ty
  refine .conv term ?_
  unfold apps
  rw [List.foldl_append,List.foldl_append]
  exact .app (convertedArgs normal .refl) .refl

theorem inferIota (sc : RowScopes d) {n live x a u}
    (ok : infer d n live g (.elim key p m bs x) = .ok a)
    (red : step (.elim key p m bs x) = some u) : Judges d g u a.ty := by
  cases x with
  | intro k j xs =>
    by_cases eq : key = k
    · subst k
      cases n with
      | zero => rw [infer] at ok; contradiction
      | succ n =>
        simp only [infer,bindOK] at ok
        obtain ⟨_,found,h⟩ := ok
        split at h
        · rename_i coverage
          simp at coverage
          simp only [bindOK] at h
          obtain ⟨_,mot,_,conv,_,subj,_,ty,h⟩ := h
          split at h
          · split at h
            · rename_i r
              have e := eq_of_beq r
              subst_vars
              rw [bindOK] at h
              obtain ⟨_,arms,h⟩ := h
              cases h
              exact iotaTyped sc ⟨found,coverage.1,coverage.2,
                convert (sound d n mot) conv,methods (sound d n) arms⟩ subj ty red
            · contradiction
          · contradiction
        · contradiction
    · simp [step,eq,guard] at red; contradiction
  | _ => simp [step] at red

theorem checkedIota {q : Request} (sc : RowScopes d) {x u}
    (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) : Judges d q.ctx u q.expected := by
  obtain ⟨_,_,_,typed,a,b,_⟩ := accepted ok
  exact .conv (inferIota sc typed red) (.common a b)
#print axioms checkedIota
end UK3
