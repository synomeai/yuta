import Yuta.Kernel.UK3.Transport
import research.kernel.UK3.Connection
import research.kernel.UK3.SigAction
namespace UK3
open UK2

section
variable {d e : Env} {abs : String → Bool} {θ : SigMap}

/-- Typing is preserved by filling the globals by `θ` and the variables by `s`
at once. Weakening, substitution, holes, definitions and linking are instances.
`P` is the invariant of `s`: renamings first, then all typed substitutions. -/
theorem acts (w : Sends d e abs θ) (sig : Signature e) (P : Sub → Ctx → Ctx → Prop)
    (var : ∀ {s g h}, P s g h → Maps e s g h)
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Judges d g t a) (ok : avoids abs t = true) :
    ∀ {s h}, P s (g.map θ.binder) h → Judges e h (run s (θ.act t)) (run s (θ.act a)) := by
  have cl := w.closed
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => (∀ x ∈ xs, avoids abs x = true) →
      ∀ {s h}, P s (g.map θ.binder) h →
      Inst e h ((seen.map θ.act).map (run s)) (tel (raises s seen.length) (bs.map θ.binder))
        ((xs.map θ.act).map (run s)))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, avoids abs z.2.2 = true) →
      (∀ z ∈ θ.cases cs, LocalRow (θ.fam key) z.1.1) → ∀ {s h}, P s (g.map θ.binder) h →
      Methods e h (θ.fam key) (run s (θ.act m)) (transformCases s (θ.cases cs))) with
  | @var g i b found =>
    intro s h p
    rw [SigMap.act,SigMap.actLift cl,runVar]
    exact var p i (θ.binder b) (by simp [found])
  | global mem eq =>
    intro s h p
    subst eq
    rw [SigMap.act,cl]
    exact w.globals _ _ mem _ _
  | univ => intro s h p; simp only [SigMap.act,runUniv]; exact .univ
  | pi _ _ l r =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act,runUniv,runPi] at l r ⊢
    exact .pi (l ok.1 p) (r ok.2 (extend p _))
  | sigma _ _ l r =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act,runUniv,runSigma] at l r ⊢
    exact .sigma (l ok.1 p) (r ok.2 (extend p _))
  | lam _ _ l r =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act,runUniv,runLam,runPi] at l ⊢
    exact .lam (l ok.1 p) (r ok.2 (extend p _))
  | app _ view _ l r =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,SigMap.actSub cl,runApp,runSub]
    exact .app (l ok.1 p) v (r (by simp [ok.2]) p)
  | pack _ view _ l r =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runSigma] at v
    simp only [SigMap.act,runUniv,runPack] at l ⊢
    exact .pack (l ok.1.1 p) v (r (by simp [ok.1.2,ok.2]) p)
  | split _ view _ _ x m b =>
    intro s h p
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,SigMap.actSub cl,runSplit,runSub]
    have body := b ok.2 (extend (extend p _) _)
    rw [SigMap.actExpose cl,runExpose] at body
    simp only [SigMap.act,runUniv] at m
    exact .split (x ok.1.1 p) v (m ok.1.2 (extend p _)) body
  | @fam key f g xs found _ r =>
    intro s h p
    obtain ⟨f',found',ix,_⟩ := w.families _ _ found
    have z := r (by simpa [avoids] using ok) p
    have eq : (f.indices.map Binder.index).map θ.binder = f'.indices.map Binder.index := by
      rw [ix]; simp [List.map_map,Function.comp_def,SigMap.binder,Binder.index]
    simp only [List.map_nil,List.length_nil,raises,eq,sig.indices _ _ found'] at z
    simp only [SigMap.act,runFam,runUniv]
    exact .fam found' z
  | @intro key f j row g xs found tag args r =>
    intro s h p
    obtain ⟨f',found',tag'⟩ := w.row found tag
    have loc := sig.rows _ _ found' _ (List.mem_of_getElem? tag')
    have z := r (by simpa [avoids] using ok) p
    have eq : (row.fields.map (Field.binding key)).map θ.binder =
        (θ.row row).fields.map (Field.binding (θ.fam key)) := by
      simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding]
    simp only [List.map_nil,List.length_nil,raises,eq,loc.1] at z
    have len : (xs.map θ.act).reverse.length = (θ.row row).fields.length := by
      simpa [SigMap.row] using instLength args
    have out : (((row.result.map (UK2.subst xs.reverse)).map θ.act).map (run s)) =
        (θ.row row).result.map (UK2.subst ((xs.map θ.act).map (run s)).reverse) := by
      have e : (row.result.map (UK2.subst xs.reverse)).map θ.act =
          (θ.row row).result.map (UK2.subst (xs.map θ.act).reverse) := by
        simp [SigMap.row,List.map_map,Function.comp_def,SigMap.actSub cl,List.map_reverse]
      rw [e,List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,loc.2.1 _ _ ha,List.map_reverse]
    rw [SigMap.act,SigMap.act,runIntro,runFam,out]
    exact .intro found' tag' z
  | @elim key f routes bs g m lv x ty ix found routes' arms _ _ view _ hm hx hs =>
    intro s h p
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    obtain ⟨f',found',ix',rows⟩ := w.families _ _ found
    simp only [ok.1.1.1,Bool.false_eq_true,ite_false] at rows
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runFam] at v
    have m' := hm ok.1.1.2 p
    rw [SigMap.onMotive ix',sig.motive _ _ found'] at m'
    have z := hs (fun z mem => ok.1.2 _ (mem_zip_arm mem)) (by
      rw [SigMap.casesZip,← rows]; exact localZip (sig.rows _ _ found') _ _) p
    rw [SigMap.casesZip,← rows,transformZip] at z
    rw [SigMap.act,SigMap.actApps,runElim,runApps]
    simp only [List.map_append,List.map_cons,List.map_nil]
    exact .elim found' (by simpa [rows] using routes') (by simpa [rows] using arms) m' (hx ok.2 p) v z
  | conv _ eq ih => intro s h p; exact .conv (ih ok p) ((SigMap.converts cl eq).mapped s)
  | nil => exact .nil
  | cons _ _ head tail =>
    rename_i ok s h p
    have a := head (ok _ (List.mem_cons_self ..)) p
    rw [SigMap.actSub cl,runSub,List.length_map] at a
    exact .cons a (tail (fun x mem => ok x (List.mem_cons_of_mem _ mem)) p)
  | empty => exact .empty
  | branch scope _ _ head tail =>
    rename_i ok loc s h p
    obtain ⟨_,sc,eq⟩ := (loc _ (List.mem_cons_self ..)).2.2 _ _ _ (SigMap.onScope cl scope) s _
    have a := head (ok _ (List.mem_cons_self ..)) p
    rw [SigMap.onExpected cl,eq] at a
    exact .branch sc a (tail (fun x mem => ok x (List.mem_cons_of_mem _ mem))
      (fun x hx => loc x (List.mem_cons_of_mem _ hx)) p)
end

variable {d : Env}
/-- The identity on signatures: renamings and substitutions. -/
theorem transport (sig : Signature d) (P : Sub → Ctx → Ctx → Prop)
    (var : ∀ {s g h}, P s g h → Maps d s g h)
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Judges d g t a) {s h} (p : P s g h) : Judges d h (run s t) (run s a) := by
  have k := acts (Sends.unit sig) sig P var extend j (avoidsNone t) (s := s) (h := h)
  simp only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] at k
  exact k p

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

/-- Both halves of the action at once. -/
theorem Sends.at {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    {s g h t a} (j : Judges d g t a) (ok : avoids abs t = true) (m : Maps e s (g.map θ.binder) h) :
    Judges e h (run s (θ.act t)) (run s (θ.act a)) :=
  acts w sig (Maps e) (fun r => r) (mapsNext sig) j ok m

/-- Only the globals are filled. -/
theorem Sends.typed {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    {g t a} (j : Judges d g t a) (ok : avoids abs t = true) :
    Judges e (g.map θ.binder) (θ.act t) (θ.act a) := by
  have m : Maps e Expr.var (g.map θ.binder) (g.map θ.binder) := by
    intro i b f; rw [idRun]; exact .var f
  simpa only [idRun,id_eq] using w.at sig j ok m

#print axioms substitution
end UK3
