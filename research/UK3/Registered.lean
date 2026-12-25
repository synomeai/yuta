import research.UK3.Fundamental

-- The environment audit supplies every premise about declared families.
namespace UK3
open UK2 Expr

def IndexTyped (d : Env) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => Judges d g a (.univ 0) ∧ IndexTyped d (.index a::g) as

def RowTyped (d : Env) (key : String) (f : Family) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => Inst d g [] (f.indices.map Binder.index) result
  | g,.stored b::fs => Judges d g b.ty (.univ 0) ∧ RowTyped d key f result (b::g) fs
  | g,.child m ix::fs => Inst d g [] (f.indices.map Binder.index) ix ∧
      RowTyped d key f result (⟨m,.fam key ix⟩::g) fs

-- Each family is typed over the older ones and has a fresh name.
def Registered : List (String × Bool × Family) → Prop
  | [] => True
  | (key,_,f)::fs => Registered fs ∧ fs.lookup key = none ∧
      ∃ d : Env, d.families = fs ∧ d.globals = [] ∧ IndexTyped d [] f.indices ∧
        ∀ row ∈ f.rows, RowTyped d key f row.result [] row.fields

def Extends (M : Model) (N : Model) := ∀ k, N.known k →
  M.known k ∧ N.data k = M.data k ∧ N.index k = M.index k

theorem knownLookup {fs : List (String × Bool × Family)} {k} (h : (model fs).known k) :
    fs.lookup k ≠ none := by
  induction fs with
  | nil => exact h.elim
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    rw [List.lookup_cons]
    rcases h with rfl | h
    · simp
    · split
      · simp
      · exact ih h

theorem plugSnoc (seen : List Expr) (x : Expr) : snoc (plug seen) x = plug (x::seen) := by
  funext i; cases i <;> simp [snoc,plug]

section
variable {d : Env} {M N : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d) (same : M.known = N.known) (ext : Extends M N)
include good sig noGlobals ad scopes same ext

omit good sig noGlobals ad scopes same in
theorem smallMeans {A P} (h : Small N A P) : Means M A P :=
  h.mono (fun _ e => e.elim) fun k n => ⟨trivial,(ext k n).2⟩

theorem smallOf {g a seen} (j : Judges d g a (.univ 0)) (v : Valid M (plug seen) g) :
    ∃ Q, Small N (UK2.subst seen a) Q := by
  obtain ⟨_,p,m⟩ := fundamental good sig noGlobals ad scopes j _ v
  rw [runUniv] at p
  cases p.ofUniv.1
  obtain ⟨_,Q,q⟩ := levelIff.mp m
  rw [runPlug] at q
  exact ⟨Q,q.mono (fun _ h => absurd h (Nat.not_lt_zero _))
    fun k h => ⟨same ▸ h,(ext k (same ▸ h)).2.1.symm,(ext k (same ▸ h)).2.2.symm⟩⟩

theorem telescopeOK {as g seen} (t : IndexTyped d g as) (v : Valid M (plug seen) g) :
    TelOK (Small N) seen (as.map Binder.index) := by
  induction as generalizing g seen with
  | nil => trivial
  | cons a as ih =>
    refine ⟨smallOf good sig noGlobals ad scopes same ext t.1 v,fun Q x q hx => ih t.2 ?_⟩
    rw [← plugSnoc]
    exact v.snoc (by rw [runPlug]; exact smallMeans ext q) hx

theorem rowOK {key f} (ix : M.index key = Args (Small N) [] (f.indices.map Binder.index))
    (tel0 : TelOK (Small N) [] (f.indices.map Binder.index))
    (cl : scopedTel 0 (f.indices.map Binder.index) = true)
    {r fs g seen} (t : RowTyped d key f r g fs) (v : Valid M (plug seen) g) :
    RowOK (Small N) (M.data key) (M.index key) r seen fs := by
  have indices : ∀ {g seen zs}, Inst d g [] (f.indices.map Binder.index) zs → Valid M (plug seen) g →
      M.index key (zs.map (UK2.subst seen)) := by
    intro g seen zs j v
    have a := fundamentalArgs good sig noGlobals ad scopes j _ v
    simp only [List.map_nil,List.length_nil] at a
    rw [fixedTel cl,runPlug] at a
    rw [ix]
    exact a.lower good (smallMeans ext) tel0
  induction fs generalizing g seen with
  | nil => exact indices t v
  | cons x fs ih =>
    cases x with
    | stored b =>
      refine ⟨smallOf good sig noGlobals ad scopes same ext t.1 v,fun Q x q hx => ih t.2 ?_⟩
      rw [← plugSnoc]
      exact v.snoc (by rw [runPlug]; exact smallMeans ext q) hx
    | child m zs =>
      have i := indices t.1 v
      refine ⟨i,fun x hx => ih t.2 ?_⟩
      rw [← plugSnoc]
      exact v.snoc (by rw [runFam,runPlug]; exact .fam trivial i) hx
end

theorem adequate {fs : List (String × Bool × Family)} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) :
    ∀ {d : Env}, d.families = fs → ∀ {M : Model}, M.Good → Extends M (model fs) → Adequate d M := by
  induction fs with
  | nil => intro d e M _ _ key f h; simp [family,e] at h
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    obtain ⟨old,fresh,d₀,df,dg,idx,rows⟩ := reg
    simp only [List.all_cons,Bool.and_eq_true] at sc
    intro d e M good ext
    have ne : ∀ k, (model fs).known k → k ≠ key := by
      rintro k h rfl; exact knownLookup h fresh
    have older : Extends M (model fs) := by
      intro k h
      have := ext k (.inr h)
      simpa [model,ne k h] using this
    intro k f' found
    by_cases eq : k = key
    · subst k
      have : f' = f := by
        simp [family,e,Pure.pure,Except.pure] at found; exact found.symm
      subst this
      have here := ext key (.inl rfl)
      simp only [model,ite_true] at here
      obtain ⟨kn,data,index⟩ := here
      have cl : scopedTel 0 (f'.indices.map Binder.index) = true := by
        have := sc.1; simp only [familyScoped,Bool.and_eq_true] at this; exact this.1.2
      -- Universes over the older families only, contexts over all of them.
      let W : Model := {M with known := (model fs).known}
      have wg : W.Good := ⟨good.candidate,good.stable,good.index⟩
      have we : Extends W (model fs) := fun k h => ⟨h,(older k h).2⟩
      have closed0 : d₀.scoped = true := by simp [Env.scoped,dg,df,sc.2]
      have ad := ih old sc.2 df wg we
      have ok0 : ∀ s, Valid W s [] := fun _ _ _ h => by simp at h
      have t := telescopeOK (N := model fs) wg (signature closed0) dg ad (rowScopes closed0) rfl we idx (ok0 (plug []))
      exact ⟨model fs,modelGood fs,older,kn,data.symm,index.symm,t,fun row m =>
        rowOK (M := W) (N := model fs) wg (signature closed0) dg ad (rowScopes closed0) rfl we index.symm t cl (rows row m) (ok0 _)⟩
    · have l : family {d with families := fs} k = .ok f' := by
        rw [← found]
        have : (k == key) = false := by simpa using eq
        simp [family,e,List.lookup_cons,this]
      exact ih old sc.2 (d := {d with families := fs}) rfl good older k f' l

-- Reading the declarations back from the audit.
private theorem indexLoop {d : Env} {fn : Expr → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → Judges d g a (.univ 0) ∧ r = .yield (.index a::g))
    {as g out} (ok : forIn as g fn = .ok out) : IndexTyped d g as := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step a g r x
    exact ⟨p,ih tail⟩

private theorem fieldLoop {d : Env} {key f result} {fn : Field → Ctx → E (ForInStep Ctx)}
    (step : ∀ a g r, fn a g = .ok r → (match a with
      | .stored b => Judges d g b.ty (.univ 0)
      | .child _ ix => Inst d g [] (Family.indices f |>.map Binder.index) ix) ∧
        r = .yield (a.binding key::g))
    {fs g out} (ok : forIn fs g fn = .ok out)
    (last : Inst d out [] (f.indices.map Binder.index) result) : RowTyped d key f result g fs := by
  induction fs generalizing g with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst ok; exact last
  | cons a as ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step a g r x
    cases a with
    | stored b => exact ⟨p,ih tail⟩
    | child m ix => exact ⟨p,ih tail⟩

private theorem rowLoop {α β : Type} {xs : List α} {init out : β} {fn : α → β → E (ForInStep β)}
    (ok : forIn xs init fn = .ok out) (P : α → Prop)
    (step : ∀ a b r, fn a b = .ok r → P a ∧ ∃ y, r = .yield y) : ∀ x ∈ xs, P x := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,_,rfl⟩ := step a init r x
    exact List.forall_mem_cons.mpr ⟨p,ih tail⟩

theorem registerTyped {d key f b out} (h : Env.globals d = [])
    (ok : registerFamily d key f b = .ok out) (old : Registered d.families) (t : Bool) :
    Registered ((key,t,f)::d.families) ∧ out = {d with families := (key,false,f)::d.families} := by
  unfold registerFamily at ok
  cases all : f.rows.all rowClosed <;> rw [all] at ok
  · contradiction
  cases dup : (d.families.lookup key).isSome <;>
    simp only [dup,Bool.false_eq_true,ite_true,ite_false] at ok
  case true => contradiction
  simp only [bindOK,pureOK] at ok
  obtain ⟨_,ix,_,rs,rfl⟩ := ok
  refine ⟨⟨old,by simpa using dup,d,rfl,h,?_,?_⟩,rfl⟩
  · apply indexLoop _ ix
    intro a g r z
    simp only [bindOK,pureOK] at z
    obtain ⟨_,i,_,e,rfl⟩ := z
    exact ⟨convert (sound d 256 i) e,rfl⟩
  · apply rowLoop rs
    intro row _ _ hrow
    simp only [bindOK,pureOK,discardOK] at hrow
    obtain ⟨_,fs,_,⟨_,r⟩,rfl⟩ := hrow
    refine ⟨fieldLoop ?_ fs (arguments (sound d 256) r),_,rfl⟩
    intro a g r z
    cases a <;> simp only [bindOK,pureOK,discardOK] at z
    · obtain ⟨_,i,_,e,_,_,rfl⟩ := z
      exact ⟨convert (sound d 256 i) e,rfl⟩
    · obtain ⟨_,⟨_,i⟩,_,_,rfl⟩ := z
      exact ⟨arguments (sound d 256) i,rfl⟩

private def declareOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

private theorem declareLoop {d out : Env} {xs : List (String × Bool × Family)}
    (h : d.globals = []) (old : Registered d.families) (ok : forIn xs d declareOne = .ok out) :
    out.families = xs.reverse ++ d.families ∧ Registered out.families := by
  induction xs generalizing d with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst out; exact ⟨rfl,old⟩
  | cons x xs ih =>
    obtain ⟨key,b,f⟩ := x
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,a,tail⟩ := ok
    unfold declareOne at a
    have e : ∃ next : Env, next.globals = [] ∧ next.families = (key,b,f)::d.families ∧
        Registered next.families ∧ forIn xs next declareOne = .ok out := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,bindOK,pureOK,declare] at a
        obtain ⟨_,q,rfl⟩ := a
        obtain ⟨c,rfl⟩ := registerTyped h q old false
        exact ⟨{d with families := (key,false,f)::d.families},h,rfl,c,tail⟩
      | true =>
        simp only [ite_true,declareData,bindOK,pureOK] at a
        obtain ⟨_,⟨_,q,_,_,rfl⟩,rfl⟩ := a
        obtain ⟨c,rfl⟩ := registerTyped h q old true
        exact ⟨{d with families := (key,true,f)::d.families,data := key::d.data},h,rfl,c,tail⟩
    obtain ⟨next,hg,hf,c,k⟩ := e
    obtain ⟨r,m⟩ := ih hg c k
    exact ⟨by simp [r,hf],m⟩

theorem auditRegistered {d : Env} {closed} (ok : d.audit closed = .ok ()) : Registered d.families := by
  unfold Env.audit at ok
  rw [bindOK] at ok
  obtain ⟨_,h,_⟩ := ok
  unfold Env.rebuild at h
  split at h
  · rw [bindOK] at h
    obtain ⟨p,f,_⟩ := h
    obtain ⟨w,c⟩ := declareLoop (d := {}) (xs := d.families.reverse) rfl trivial f
    simp only [List.reverse_reverse,List.append_nil] at w
    exact w ▸ c
  · contradiction

theorem auditAdequate {d : Env} {closed} (ok : d.audit closed = .ok ()) :
    Adequate {d with globals := []} (model d.families) :=
  adequate (auditRegistered ok) ((Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2) rfl
    (modelGood _) fun _ h => ⟨h,rfl,rfl⟩

#print axioms auditAdequate
end UK3
