import research.kernel.UK3.Expansion

namespace UK3.Delta
open UK2

def Images (d : Env) (ds : Table) :=
  ∀ e ∈ d.globals, Judges {d with globals := []} [] (expand ds (.global e.name)) (expand ds e.binding.ty)

-- A fresh declaration cannot change the meaning of a previously checked term.
def Fresh (es : List Entry) (key : String) := ∀ e ∈ es, e.name ≠ key

/-- A name that was not declared cannot occur. -/
theorem _root_.UK3.SigMap.unaffected {t a : Expr} {key : String} {d g} (j : Judges d g t a)
    (fresh : Delta.Fresh d.globals key) (θ : SigMap) (x : Expr) :
    SigMap.act ⟨θ.fam,fun k => if k = key then x else θ.glob k⟩ t = θ.act t := by
  let η : SigMap := ⟨θ.fam,fun k => if k = key then x else θ.glob k⟩
  change η.act t = θ.act t
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => xs.map η.act = xs.map θ.act)
    (motive_3 := fun _ _ _ cs _ => (cs.map (fun x => x.2.2)).map η.act =
      (cs.map (fun x => x.2.2)).map θ.act) with
  | global mem eq =>
    have neq := fresh _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
    subst_vars
    simp [SigMap.act,η,neq]
  | elim f routes arms _ _ _ _ l r w =>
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
    simp only [SigMap.act,l,r,w]
    rfl
  | _ => simp_all only [SigMap.act,List.map_cons,List.map_nil,List.cons.injEq] <;> rfl

theorem unaffected {d g t a} (j : Judges d g t a) {key} (h : Fresh d.globals key)
    (ds : Table) (u : Expr) : expand ((key,u)::ds) t = expand ds t := by
  rw [← SigMap.actTable,← SigMap.actTable,SigMap.tableCons]
  exact SigMap.unaffected j h _ u

theorem extendInfo {d e out body} (h : Env.extend d e = .ok out)
    (src : e.source = .definition body) : Fresh d.globals e.name ∧
    (∃ a, Judges d [] e.binding.ty a) ∧ out = {d with globals := e::d.globals} := by
  unfold Env.extend at h
  simp only [src] at h
  split at h
  · contradiction
  · rename_i no
    simp only [bindOK,pureOK] at h
    obtain ⟨_,a,_,_,_,_,_,_,_,_,_,_,eq⟩ := h
    exact ⟨by simpa [Fresh,List.any_eq_true] using no,⟨_,sound d _ a⟩,eq.symm⟩

-- This invariant persists as the verified prefix grows. It also protects
-- the *types* of old definitions when a new name is entered in the table.
private def SafeTypes (es : List Entry) := ∀ e ∈ es, ∀ key, Fresh es key → ∀ ds u,
    expand ((key,u)::ds) e.binding.ty = expand ds e.binding.ty

private theorem freshTail {es e key} (h : Fresh (e::es) key) : Fresh es key :=
  fun a m => h a (List.mem_cons_of_mem _ m)

theorem globalImages {d : Env} (_ok : d.audit true = .ok ())
    (start : ∃ out, forIn d.globals.reverse {d with globals := []} extendOne = .ok out)
    (translate : ∀ (es : List Entry) (ds : Table), Closed ds → Images {d with globals := es} ds →
      ∀ {t a}, Judges {d with globals := es} [] t a →
      Judges {d with globals := []} [] (expand ds t) (expand ds a)) :
    Images d (definitions d) := by
  have go : ∀ (rest es : List Entry) (ds : Table) (out : Env),
      forIn rest {d with globals := es} extendOne = .ok out →
      SafeTypes es → Closed ds → Images {d with globals := es} ds →
      Images {d with globals := rest.reverse ++ es} (rest.foldl add ds) := by
    intro rest
    induction rest with
    | nil => intros; assumption
    | cons e rest ih =>
      intro es ds out h safe cl im
      rw [List.forIn_cons,bindOK] at h
      obtain ⟨_,x,tail⟩ := h
      unfold extendOne at x
      cases src : e.source with
      | moduleInput | external => rw [src] at x; contradiction
      | definition body =>
        simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
        obtain ⟨_,check,eq⟩ := x
        cases eq
        obtain ⟨fresh,⟨_,ty⟩,eq⟩ := extendInfo check src
        rw [eq] at tail
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
        apply ih (e::es) (add ds e) out tail _ (addClosed cl check)
        · intro z mem
          rw [add,src]
          cases List.mem_cons.mp mem with
          | inl same =>
            subst z
            rw [unaffected ty fresh]
            simp only [expand,List.lookup_cons,beq_self_eq_true,Option.getD_some]
            exact translate es ds cl im (extendBody check src)
          | inr old =>
            rw [safe z old _ fresh]
            have neq := fresh z old
            simpa [expand,List.lookup_cons,beq_eq_false_iff_ne.mpr neq] using im z old
        · intro z mem key k table u
          cases List.mem_cons.mp mem with
          | inl same => subst z; exact unaffected ty (freshTail k) table u
          | inr old => exact safe z old key (freshTail k) table u
  obtain ⟨out,start⟩ := start
  have result := go d.globals.reverse [] [] out start (by simp [SafeTypes]) (by simp [Closed])
    (by simp [Images])
  rw [List.reverse_reverse,List.append_nil] at result
  exact result

#print axioms globalImages
end UK3.Delta
