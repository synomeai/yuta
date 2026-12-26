import Yuta.Kernel.UK3.Expansion
import Yuta.Kernel.UK3.Signature
import Yuta.Kernel.UK2.Normalization
namespace UK3.Delta
open UK2

theorem noGlobals {d g t a} (j : Judges d g t a) (h : d.globals = [])
    (ds : List (String × Expr)) : expand ds t = t := by
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => xs.map (expand ds) = xs)
    (motive_3 := fun _ _ _ cs _ => (cs.map (fun x => x.2.2)).map (expand ds) =
      cs.map (fun x => x.2.2)) with
  | global e _ => simp [h] at e
  | elim _ routes arms _ _ _ _ l r w =>
    have cut : ∀ (rs : List (Row × Nat)) (p : Routes) (bs : List Expr),
        rs.length = bs.length → p.length = bs.length →
        ((rs.zip (p.zip bs)).map (fun x => x.2.2)) = bs := by
      intro rs
      induction rs with
      | nil => intros p bs h _; cases bs <;> simp_all
      | cons x xs ih =>
        intro p bs h k
        cases p <;> cases bs <;> simp_all
    rw [cut _ _ _ (by simpa using arms.symm) (routes.trans arms.symm)] at w
    rw [expand,l,r,w]
  | _ => simp_all only [expand,List.map_cons,List.map_nil,List.cons.injEq]

private theorem noGlobalsArgs {d : Env} {g xs bs u}
    (ok : checkArgs (fun live => infer d limit live g) false bs xs = .ok u)
    (h : d.globals = []) (ds : List (String × Expr)) : xs.map (expand ds) = xs := by
  have j : Inst d g [] bs xs := arguments (sound d _) ok
  clear ok
  generalize e : ([] : List Expr) = past at j
  clear e
  induction xs generalizing past bs with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | cons a b => rw [List.map_cons,noGlobals a h,ih _ b]

private theorem forAll {α β : Type} {xs : List α} {init out : β} {fn : α → β → E (ForInStep β)}
    (ok : forIn xs init fn = .ok out) (P : α → Prop)
    (step : ∀ a b r, fn a b = .ok r → P a ∧ ∃ y, r = .yield y) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,_,rfl⟩ := step a init r x
    exact List.forall_mem_cons.mpr ⟨p,ih tail⟩

private def Clean (ds : List (String × Expr)) (key : String) (f : Family) :=
  f.indices.map (expand ds) = f.indices ∧ ∀ row ∈ f.rows,
    (∀ field ∈ row.fields, expand ds (field.binding key).ty = (field.binding key).ty) ∧
      row.result.map (expand ds) = row.result

private theorem reg {d key f b out} (h : Env.globals d = [])
    (ok : registerFamily d key f b = .ok out) (ds : List (String × Expr)) :
    Clean ds key f ∧ out = {d with families := (key,false,f)::d.families} := by
  unfold registerFamily at ok
  cases all : f.rows.all rowClosed <;> rw [all] at ok
  · contradiction
  cases dup : (d.families.lookup key).isSome <;>
    simp only [dup,Bool.false_eq_true,ite_true,ite_false] at ok
  case true => contradiction
  simp only [bindOK,pureOK] at ok
  obtain ⟨_,ix,_,rs,rfl⟩ := ok
  refine ⟨⟨?_,?_⟩,rfl⟩
  · apply Eq.trans _ (List.map_id (l := f.indices))
    apply List.map_congr_left
    apply forAll ix
    intro a g r z
    simp only [bindOK,pureOK] at z
    obtain ⟨_,i,_,_,rfl⟩ := z
    exact ⟨noGlobals (sound d _ i) h ds,_,rfl⟩
  · apply forAll rs
    intro row _ _ hrow
    simp only [bindOK,pureOK,discardOK] at hrow
    obtain ⟨_,fs,_,⟨_,r⟩,rfl⟩ := hrow
    refine ⟨⟨?_,noGlobalsArgs r h ds⟩,_,rfl⟩
    apply forAll fs
    intro a g r z
    cases a <;> simp only [bindOK,pureOK,discardOK] at z
    · obtain ⟨_,i,_,_,_,_,rfl⟩ := z
      exact ⟨noGlobals (sound d _ i) h ds,_,rfl⟩
    · obtain ⟨_,⟨_,i⟩,_,_,rfl⟩ := z
      exact ⟨by simp [Field.binding,expand,noGlobalsArgs i h ds],_,rfl⟩

private def regOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

private theorem regLoop {d out : Env} {xs : List (String × Bool × Family)}
    (h : d.globals = []) (ok : forIn xs d regOne = .ok out) (ds : List (String × Expr)) :
    out.globals = [] ∧ out.families = xs.reverse ++ d.families ∧
      ∀ z ∈ xs, Clean ds z.1 z.2.2 := by
  induction xs generalizing d with
  | nil =>
    simp only [List.forIn_nil,pureOK] at ok
    subst out; simp [h]
  | cons x xs ih =>
    obtain ⟨key,b,f⟩ := x
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,a,tail⟩ := ok
    unfold regOne at a
    have e : ∃ next : Env, Clean ds key f ∧ next.globals = [] ∧ next.families = (key,b,f)::d.families ∧
        forIn xs next regOne = .ok out := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,bindOK,pureOK,declare] at a
        obtain ⟨_,q,rfl⟩ := a
        obtain ⟨c,rfl⟩ := reg h q ds
        exact ⟨{d with families := (key,false,f)::d.families},c,h,rfl,tail⟩
      | true =>
        simp only [ite_true,declareData,bindOK,pureOK] at a
        obtain ⟨_,⟨_,q,_,_,rfl⟩,rfl⟩ := a
        obtain ⟨c,rfl⟩ := reg h q ds
        exact ⟨{d with families := (key,true,f)::d.families,data := key::d.data},c,h,rfl,tail⟩
    obtain ⟨next,clean,hg,hf,k⟩ := e
    obtain ⟨l,r,m⟩ := ih hg k
    exact ⟨l,by simp [r,hf],List.forall_mem_cons.mpr ⟨clean,m⟩⟩

private theorem audited {d : Env} (ok : d.audit true = .ok ()) (ds : List (String × Expr)) :
    (∀ z ∈ d.families, Clean ds z.1 z.2.2) ∧
    ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out := by
  unfold Env.audit at ok
  rw [bindOK] at ok
  obtain ⟨_,h,_⟩ := ok
  unfold Env.rebuild at h
  split at h
  · rw [bindOK] at h
    obtain ⟨p,f,h⟩ := h
    simp only at h
    split at h
    · rename_i sameData
      rw [bindOK] at h
      obtain ⟨out,g,_⟩ := h
      obtain ⟨v,w,c⟩ := regLoop (d := {}) (xs := d.families.reverse) rfl f ds
      simp only [List.reverse_reverse,List.append_nil] at w
      have eq : {d with globals := []} = p := by
        have data := eq_of_beq sameData
        cases p; simp_all
      rw [eq]
      exact ⟨fun z mem => c z (List.mem_reverse.mpr mem),out,g⟩
    · contradiction
  · contradiction

theorem familyClean {d : Env} (ok : d.audit true = .ok ()) {key f} (found : family d key = .ok f)
    (ds : List (String × Expr)) :
    f.indices.map (expand ds) = f.indices ∧ ∀ row ∈ f.rows,
    (∀ field ∈ row.fields, expand ds (field.binding key).ty = (field.binding key).ty) ∧
      row.result.map (expand ds) = row.result := by
  unfold family at found
  split at found
  · rename_i transparent _ pair
    cases found
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
    refine (audited ok ds).1 (key,transparent,f) ?_
    rw [eq]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · contradiction

theorem familyPrefix {d : Env} (ok : d.audit true = .ok ()) :
    ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out :=
  (audited ok []).2

#print axioms familyClean
#print axioms familyPrefix
end UK3.Delta
