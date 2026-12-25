import research.UK3.Connection
namespace UK3
open UK2

def LocalRow (key : String) (row : Row) :=
  (∀ s, tel s (row.fields.map (Field.binding key)) = row.fields.map (Field.binding key)) ∧
  (∀ s a, a ∈ row.result → run (raises s row.fields.length) a = a) ∧
  ∀ bits m b, branchScope key row bits m = .ok b → ∀ s j,
    ∃ b', branchScope key row bits (run s m) = .ok b' ∧
      run s (b.expected key j row m) = b'.expected key j row (run s m)

structure Signature (d : Env) : Prop where
  globals : ∀ e i, (e,i) ∈ d.globals.zipIdx → ∀ s, run s e.binding.ty = e.binding.ty
  indices : ∀ key f, family d key = .ok f → ∀ s,
    tel s (f.indices.map Binder.index) = f.indices.map Binder.index
  motive : ∀ key f, family d key = .ok f → ∀ s l, run s (motiveTy key f l) = motiveTy key f l
  rows : ∀ key f, family d key = .ok f → ∀ row ∈ f.rows, LocalRow key row

def Maps (d : Env) (s : Sub) (g h : Ctx) :=
  ∀ i b, g[i]? = some b → Judges d h (s i) (run s (lift (i+1) b.ty))

def transformCases (s : Sub) (cs : Cases) : Cases :=
  cs.map fun x => (x.1,x.2.1,run s x.2.2)

theorem transformZip (s : Sub) (rs : List (Row × Nat)) (p : Routes) (bs : List Expr) :
    transformCases s (rs.zip (p.zip bs)) = rs.zip (p.zip (bs.map (run s))) := by
  induction rs generalizing p bs with
  | nil => rfl
  | cons x xs ih =>
    cases p <;> cases bs <;> simp [transformCases] at ih ⊢
    exact ih _ _

theorem localZip {key f} (h : ∀ row ∈ Family.rows f, LocalRow key row)
    (p : Routes) (bs : List Expr) :
    ∀ z ∈ f.rows.zipIdx.zip (p.zip bs), LocalRow key z.1.1 := by
  intro z mem
  exact h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1))

variable {d : Env}
theorem transport (sig : Signature d) (P : Sub → Ctx → Ctx → Prop)
    (var : ∀ {s g h}, P s g h → Maps d s g h)
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Judges d g t a) :
    ∀ {s h}, P s g h → Judges d h (run s t) (run s a) := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => ∀ {s h}, P s g h →
      Inst d h (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, LocalRow key z.1.1) → ∀ {s h}, P s g h →
      Methods d h key (run s m) (transformCases s cs)) with
  | var found => intro s h w; rw [runVar]; exact var w _ _ found
  | global mem eq =>
    intro s h w
    rw [runGlobal,sig.globals _ _ mem]
    exact .global mem eq
  | univ => intro s h w; simp only [runUniv]; exact .univ
  | pi _ _ l r =>
    intro s h w
    rw [runPi,runUniv]
    simp only [runUniv] at l r
    exact .pi (l w) (r (extend w _))
  | sigma _ _ l r =>
    intro s h w
    rw [runSigma,runUniv]
    simp only [runUniv] at l r
    exact .sigma (l w) (r (extend w _))
  | lam _ _ l r =>
    intro s h w
    rw [runLam,runPi]
    simp only [runUniv] at l
    exact .lam (l w) (r (extend w _))
  | app _ view _ l r =>
    intro s h w
    have v := view.mapped s
    rw [runPi] at v
    rw [runApp,runSub]
    exact .app (l w) v (r w)
  | pack _ view _ l r =>
    intro s h w
    have v := view.mapped s
    rw [runSigma] at v
    rw [runPack]
    simp only [runUniv] at l
    exact .pack (l w) v (r w)
  | split _ view _ _ x m e =>
    intro s h w
    have v := view.mapped s
    rw [runSigma] at v
    rw [runSplit,runSub]
    have body := e (extend (extend w _) _)
    rw [runExpose] at body
    simp only [runUniv] at m
    exact .split (x w) v (m (extend w _)) body
  | fam f _ r =>
    intro s h w
    rw [runFam,runUniv]
    have z := r w
    simp only [List.length_nil,raises,sig.indices _ _ f] at z
    exact .fam f z
  | @intro key f j row g xs found tag args r =>
    intro s h w
    have loc := sig.rows _ _ found _ (List.mem_of_getElem? tag)
    have z := r w
    simp only [List.length_nil,raises,loc.1] at z
    rw [runIntro,runFam]
    have len : xs.reverse.length = row.fields.length := by simpa using instLength args
    have eq : (row.result.map (UK2.subst xs.reverse)).map (run s) =
        row.result.map (UK2.subst (xs.map (run s)).reverse) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,loc.2.1 _ _ ha,List.map_reverse]
    rw [eq]
    exact .intro found tag z
  | elim f p b _ _ view _ m x arms =>
    intro s h w
    have v := view.mapped s
    rw [runFam] at v
    have a := m w
    rw [sig.motive _ _ f] at a
    have z := arms (localZip (sig.rows _ _ f) _ _) w
    rw [transformZip] at z
    rw [runElim,runApps,List.map_append,List.map_cons,List.map_nil]
    exact .elim f p (by simpa) a (x w) v z
  | conv _ eq ih => intro s h w; exact .conv (ih w) (eq.mapped s)
  | nil => exact .nil
  | cons _ _ head tail =>
    rename_i s h w
    have a := head w
    rw [runSub] at a
    exact .cons a (tail w)
  | empty => exact .empty
  | @branch key row bits m b g arm j rest scope _ _ head tail =>
    rename_i loc s h w
    obtain ⟨_,ok,eq⟩ := (loc _ (List.mem_cons_self ..)).2.2 _ _ _ scope s j
    have a := head w
    rw [eq] at a
    exact .branch ok a (tail (fun x hx => loc x (List.mem_cons_of_mem _ hx)) w)

def Ren (s : Sub) (g h : Ctx) :=
  ∀ i b, g[i]? = some b → ∃ j c, h[j]? = some c ∧ s i = .var j ∧
    run s (lift (i+1) b.ty) = lift (j+1) c.ty

theorem wkType (s : Sub) (n : Nat) (a : Expr) :
    run (up s) (lift (n+1) a) = lift 1 (run s (lift n a)) := by
  rw [← lift_add]
  exact runLift s 1 _

theorem renNext {s g h} (w : Ren s g h) (a : Binder) :
    Ren (up s) (a::g) (onBinder s a::h) := by
  intro i b e
  cases i with
  | zero =>
    simp at e
    subst b
    exact ⟨0,_,rfl,rfl,runLift s 1 a.ty⟩
  | succ i =>
    obtain ⟨j,c,jc,eq,ty⟩ := w i b (by simpa using e)
    refine ⟨j+1,c,by simpa using jc,?_,?_⟩
    · simp [up,eq,lift,mapVars]
    · rw [wkType,ty,lift_add]

theorem weaken (sig : Signature d) {g t a} (j : Judges d g t a) (b : Binder) :
    Judges d (b::g) (lift 1 t) (lift 1 a) := by
  have var : ∀ {s g h}, Ren s g h → Maps d s g h := by
    intro s g h r i c e
    obtain ⟨k,v,found,eq,ty⟩ := r i c e
    rw [eq,ty]
    exact .var found
  rw [← runShift]
  apply transport sig Ren var renNext j
  intro i c e
  exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩

theorem mapsNext (sig : Signature d) {s g h} (w : Maps d s g h) (a : Binder) :
    Maps d (up s) (a::g) (onBinder s a::h) := by
  intro i b e
  cases i with
  | zero =>
    simp at e
    subst b
    rw [up,show run (up s) (lift 1 a.ty) = lift 1 (run s a.ty) from runLift s 1 _]
    exact .var (b := onBinder s a) rfl
  | succ i =>
    rw [up,wkType]
    exact weaken sig (w i b (by simpa using e)) _

theorem substitution (sig : Signature d) {s g h t a} (j : Judges d g t a)
    (w : Maps d s g h) : Judges d h (run s t) (run s a) :=
  transport sig (Maps d) (fun r => r) (mapsNext sig) j w

#print axioms substitution
end UK3
