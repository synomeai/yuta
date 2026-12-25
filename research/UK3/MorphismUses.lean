import research.UK3.MorphismLaws

/-! Unfolding definitions as a filled telescope, and normalization of programs
whose holes were filled after checking. -/
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e : Env}

/-- The table of definitions as an action. -/
def SigMap.table (ds : Delta.Table) : SigMap := ⟨id,fun k => (ds.lookup k).getD (.global k)⟩

theorem SigMap.actTable (ds : Delta.Table) (t : Expr) : (SigMap.table ds).act t = expand ds t := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (SigMap.table ds).act = xs.map (expand ds)) <;>
    simp_all [SigMap.act,expand,SigMap.table]

theorem tableCons (ds : Delta.Table) (key : String) (x : Expr) :
    SigMap.table ((key,x)::ds) = ⟨(SigMap.table ds).fam,fun k => if k = key then x else (SigMap.table ds).glob k⟩ := by
  unfold SigMap.table
  congr 1
  funext k
  by_cases h : k = key
  · simp [h]
  · have ne : (k == key) = false := beq_eq_false_iff_ne.mpr h
    simp [List.lookup_cons,h,ne]

/-- A term that no table changes mentions no global. -/
theorem SigMap.actClean {t : Expr} (clean : ∀ ds, expand ds t = t) (φ : String → String)
    (g g' : String → Expr) : SigMap.act ⟨φ,g⟩ t = SigMap.act ⟨φ,g'⟩ t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (∀ ds, xs.map (expand ds) = xs) →
      xs.map (SigMap.act ⟨φ,g⟩) = xs.map (SigMap.act ⟨φ,g'⟩)) with
  | global key =>
    have h := clean [(key,.univ 0)]
    simp [expand] at h
  | _ => simp_all [SigMap.act,expand,forall_and]

theorem auditClean (ok : d.audit true = .ok ()) {key f} (found : family d key = .ok f)
    (φ : String → String) (g g' : String → Expr) :
    f.indices.map (SigMap.act ⟨φ,g⟩) = f.indices.map (SigMap.act ⟨φ,g'⟩) ∧
      f.rows.map (SigMap.row ⟨φ,g⟩) = f.rows.map (SigMap.row ⟨φ,g'⟩) := by
  have h := Delta.familyClean ok found
  have all : ∀ {xs : List Expr}, (∀ ds, xs.map (expand ds) = xs) →
      xs.map (SigMap.act ⟨φ,g⟩) = xs.map (SigMap.act ⟨φ,g'⟩) := by
    intro xs clean
    apply List.map_congr_left
    intro t mem
    refine SigMap.actClean (fun ds => ?_) φ g g'
    have eq := clean ds
    rw [List.map_eq_iff] at eq
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    simpa [lt] using (eq i).symm
  refine ⟨all fun ds => (h ds).1,?_⟩
  apply List.map_congr_left
  intro r mem
  simp only [SigMap.row,Row.mk.injEq]
  refine ⟨?_,all fun ds => ((h ds).2 r mem).2⟩
  apply List.map_congr_left
  intro x hx
  have ty := fun ds => ((h ds).2 r mem).1 x hx
  cases x with
  | stored b =>
    simp only [SigMap.field,SigMap.binder]
    rw [SigMap.actClean (t := b.ty) (fun ds => ty ds) φ g g']
  | child m ix =>
    simp only [SigMap.field]
    rw [all (xs := ix) fun ds => by simpa [Field.binding,expand] using ty ds]

/-- Families need to be compared only once, whatever fills the globals. -/
theorem familiesOf {A : String → Bool} {φ : String → String} (ok : d.audit true = .ok ())
    (h : ∀ key f, family d key = .ok f → ∃ f', family e (φ key) = .ok f' ∧
      f'.indices = f.indices.map (SigMap.act ⟨φ,.global⟩) ∧
      (if A key then f.rows = [] else f'.rows = f.rows.map (SigMap.row ⟨φ,.global⟩))) :
    Families d e A φ := by
  intro g key f found
  obtain ⟨f',found',ix,rows⟩ := h key f found
  obtain ⟨a,b⟩ := auditClean ok found φ .global g
  exact ⟨f',found',ix.trans a,by split at rows <;> simp_all⟩

theorem sameFamilies (ok : d.audit true = .ok ()) :
    Families d {d with globals := []} (fun _ => false) id := by
  apply familiesOf ok
  intro key f found
  have act : SigMap.act ⟨id,.global⟩ = id := funext SigMap.actId
  have fld : SigMap.field ⟨id,.global⟩ = id := by
    funext x; cases x <;> simp [SigMap.field,SigMap.binder,act]
  have row : SigMap.row ⟨id,.global⟩ = id := by funext r; simp [SigMap.row,act,fld]
  exact ⟨f,found,by simp [act],by simp [row]⟩

theorem avoidsNone (t : Expr) : avoids (fun _ => false) t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ x ∈ xs, avoids (fun _ => false) x = true) <;>
    simp_all [avoids]
  rename_i mem
  rcases mem with rfl | mem
  · assumption
  · simp_all

theorem wireZeros (n : Nat) (u : Uses) : wire (List.replicate n zero) u = zero := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,wire,ih,scaleZero,zeroPlus]

private theorem kept {u : Uses} {xs : List (Entry × Nat)} {v}
    (ok : (forIn xs PUnit.unit fun (x : Entry × Nat) _ => do
      let r := u x.2
      if (r.get 0 != 0) = true then do
        unless (x.1.binding.mode.weight.get 0 == .many) = true do throw "global capture"
        x.1.binding.close true r
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : E PUnit) = .ok v) :
    ∀ x ∈ xs, (u x.2).get 0 = 0 ∨ x.1.binding.mode.weight.get 0 = .many := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,head,tail⟩ := ok
    by_cases z : (u x.2).get 0 = 0
    · simp [z] at head
      cases head
      exact List.forall_mem_cons.mpr ⟨.inl z,ih tail⟩
    · by_cases m : x.1.binding.mode.weight.get 0 = .many
      · have : ∃ s, r = .yield s := by
          simp only [bne_iff_ne,ne_eq,z,not_false_eq_true,ite_true,m,beq_self_eq_true,bindOK,pureOK] at head
          obtain ⟨_,_,_,_,rfl⟩ := head
          exact ⟨_,rfl⟩
        obtain ⟨_,rfl⟩ := this
        exact List.forall_mem_cons.mpr ⟨.inr m,ih tail⟩
      · simp [z,m,throw] at head
        contradiction

theorem extendUse {a out body} (h : Env.extend d a = .ok out) (src : a.source = .definition body) :
    ∃ p, infer d limit true [] body = .ok p ∧ same p.ty a.binding.ty = .ok () ∧
      Capture (resources d []) p.use := by
  unfold Env.extend at h
  simp only [src] at h
  split at h
  · contradiction
  · simp only [bindOK] at h
    obtain ⟨_,_,_,_,_,_,p,run,_,eq,_,loop,_⟩ := h
    refine ⟨p,run,eq,?_⟩
    intro i b found
    simp only [resources,List.nil_append,List.getElem?_map,Option.map_eq_some_iff] at found
    obtain ⟨x,found,rfl⟩ := found
    exact (kept loop (x,i) (List.mem_zipIdx_iff_getElem?.mpr found)).symm

theorem captureUpper {g : Ctx} {u : Uses} (h : Capture g u) : Usage.Upper g u := by
  intro i b found
  rcases h i b found with m | z
  · rw [m]; cases (u i).get 0 <;> decide
  · rw [z]; exact Nat.zero_le _

/-- Definitions of an audited environment form a filled telescope over its
families, and their images use nothing. -/
theorem unfolding (ok : d.audit true = .ok ()) :
    Filled d {d with globals := []} (fun _ => false) d.globals (SigMap.table (definitions d))
      (List.replicate d.globals.length zero) := by
  have sc := Env.auditScoped ok
  have sig : Signature {d with globals := []} :=
    signature (by simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp sc).2)
  have go : ∀ (rest es : List Entry) (ds : Delta.Table) (out : Env),
      forIn rest {d with globals := es} Delta.extendOne = .ok out →
      Filled d {d with globals := []} (fun _ => false) es (SigMap.table ds) (List.replicate es.length zero) →
      Filled d {d with globals := []} (fun _ => false) (rest.reverse ++ es)
        (SigMap.table (rest.foldl Delta.add ds)) (List.replicate (rest.reverse ++ es).length zero) := by
    intro rest
    induction rest with
    | nil => intros; assumption
    | cons a rest ih =>
      intro es ds out h w
      rw [List.forIn_cons,bindOK] at h
      obtain ⟨_,x,tail⟩ := h
      unfold Delta.extendOne at x
      cases src : a.source with
      | moduleInput | external => rw [src] at x; contradiction
      | definition body =>
        simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
        obtain ⟨_,check,eq⟩ := x
        cases eq
        obtain ⟨fresh,ty,eq⟩ := Delta.extendInfo check src
        obtain ⟨p,run,same,cap⟩ := extendUse check src
        rw [eq] at tail
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
        apply ih (a::es) (Delta.add ds a) out tail
        rw [Delta.add,src]
        simp only
        rw [tableCons,List.length_cons,List.replicate_succ,← SigMap.actTable]
        have image := w.morphism.spends sig (counts _ _ run) (avoidsNone _) w.closedFlow (captureUpper cap)
        rw [wireZeros] at image
        exact .cons w fresh ty (w.morphism.typed sig (convert (sound _ _ run) same) (avoidsNone _))
          (fun _ => image) (fun _ _ _ _ => .inr rfl)
  obtain ⟨out,start⟩ := Delta.familyPrefix ok
  have w := go d.globals.reverse [] [] out start (.nil (sameFamilies ok))
  rw [List.reverse_reverse,List.append_nil] at w
  exact w

/-- Unfolding definitions keeps the usage of every variable. Typing alone was
`Delta.checkedExpansion`; both are now the same instance of one theorem. -/
theorem expandedUse {q : Request} {t} (h : q.check d t = .ok ()) :
    let g := q.ctx.map (Delta.onBinding (definitions d))
    Judges {d with globals := []} g (expanded d t) (expanded d q.expected) ∧
    ∃ p, infer d limit true q.ctx t = .ok p ∧
      Spends {d with globals := []} g (expanded d t) (fun i => if i < g.length then p.use i else 0) ∧
      InBudget (resources {d with globals := []} g) (fun i => if i < g.length then p.use i else 0) := by
  obtain ⟨form,p,a,run,na,ne,budget⟩ := accepted h
  have ok : d.audit true = .ok () := (checkedForm h).1
  have sc := Env.auditScoped ok
  have sig : Signature {d with globals := []} :=
    signature (by simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp sc).2)
  have w := unfolding ok
  have typed := (checkedType h)
  obtain ⟨x,y⟩ := w.preserves sig typed (counts d _ run) (avoidsNone t) (Usage.upperBudget budget)
  have z := besidesBudget (e := {d with globals := []}) (θ := SigMap.table (definitions d))
    (vs := List.replicate d.globals.length zero) (by intro _ _ i; exact i.elim0) budget
  have g : q.ctx.map (SigMap.table (definitions d)).binder = q.ctx.map (Delta.onBinding (definitions d)) :=
    List.map_congr_left fun b _ => by simp [SigMap.binder,Delta.onBinding,SigMap.actTable]
  have u : besides (wire (List.replicate d.globals.length zero)) q.ctx.length p.use =
      fun i => if i < q.ctx.length then p.use i else 0 := by
    funext i; rw [besidesAt,wireZeros]; rfl
  rw [g,SigMap.actTable] at y
  rw [g,SigMap.actTable,SigMap.actTable] at x
  rw [u] at y z
  rw [g] at z
  simp only [List.length_map]
  exact ⟨x,p,run,y,z⟩

/-! Programs filled after checking -/

/-- `e` has been audited, but the filled term has not been checked. Only the
morphism is needed: it terminates and computes to a value of its type. -/
theorem Morphism.canonical {A : String → Bool} {θ : SigMap} (ok : e.audit true = .ok ())
    (w : Morphism d {e with globals := []} A θ) {t a} (j : Judges d [] t a)
    (av : avoids A t = true) :
    ∃ b u, Canonical.Value {e with globals := []} (θ.act a) u ∧
      ∀ n ≥ b, computeAt n (θ.act t) = .ok u := by
  have sc : Env.scoped {e with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  have k := w.typed (signature sc) j av
  obtain ⟨b,u,all⟩ := Compute.ends (strongNormalization ok .nil k)
  have p := all b (Nat.le_refl _)
  have r := multiType sc k (Compute.star p)
  have n : normal u = true := completeForm p (Delta.noGlobals r rfl)
  exact ⟨b,u,Canonical.value r n,all⟩

#print axioms unfolding
#print axioms expandedUse
#print axioms Morphism.canonical
end UK3
