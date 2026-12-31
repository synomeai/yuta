import research.RegistryAudit
import Yuta.Kernel.Registered
import Yuta.Kernel.CanonicalHeads
import Yuta.Kernel.ComputeEnds
import research.EnvironmentFundamental

-- The environment audit supplies every premise about declared families.
namespace Yuta.Metatheory
open Yuta.Term Expr

section
variable {d : Env} {M N : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d) (same : M.known = N.known) (ext : Extends M N)
include good sig noGlobals ad scopes same ext

theorem smallOf {g a seen} (j : Judges d g a (.univ 0)) (v : Valid M (plug seen) g) :
    ∃ Q, Small N (Yuta.Term.subst seen a) Q := by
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
      M.index key (zs.map (Yuta.Term.subst seen)) := by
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

theorem adequatePrior {fs : List (String × Bool × Family)} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) :
    ∀ {d : Env}, d.families = fs → ∀ {M : Model}, M.Good → Extends M (model fs) → ∀ k f, family d k = .ok f → FamilyOK M k f (model (prior fs k)) := by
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
      have ad : Adequate d₀ W := fun k g h => ⟨_,ih old sc.2 df wg we k g h⟩
      have ok0 : ∀ s, Valid W s [] := fun _ _ _ h => by simp at h
      have t := telescopeOK (N := model fs) wg (signature closed0) dg ad (rowScopes closed0) rfl we idx (ok0 (plug []))
      simp only [prior,ite_true]
      exact ⟨modelGood fs,older,kn,data.symm,index.symm,t,fun row m =>
        rowOK (M := W) (N := model fs) wg (signature closed0) dg ad (rowScopes closed0) rfl we index.symm t cl (rows row m) (ok0 _)⟩
    · have l : family {d with families := fs} k = .ok f' := by
        rw [← found]
        have : (k == key) = false := by simpa using eq
        simp [family,e,List.lookup_cons,this]
      simpa only [prior,ite_eq_right eq] using ih old sc.2 (d := {d with families := fs}) rfl good older k f' l

theorem adequate {fs : List (String × Bool × Family)} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) :
    ∀ {d : Env}, d.families = fs → ∀ {M : Model}, M.Good → Extends M (model fs) → Adequate d M :=
  fun {_} e {_} good ext k f h => ⟨_,adequatePrior reg sc e good ext k f h⟩

theorem auditAdequate {d : Env} {closed} (ok : d.audit closed = .ok ()) :
    Adequate {d with globals := []} (model d.families) :=
  adequate (auditRegistered ok) ((Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2) rfl
    (modelGood _) fun _ h => ⟨h,rfl,rfl⟩

-- Abstract models need not be interpretations of a declaration table.
section
variable {d : Env} {M : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d)
include good sig noGlobals ad scopes

theorem Formed.valid {g} (h : Formed d g) : ∀ k, Valid M (fun i => .var (i+k)) g := by
  induction h with
  | nil => intro _ i _ e; simp at e
  | @cons g _ b _ j ih =>
    intro k
    have v := ih (k+1)
    obtain ⟨_,p,m⟩ := fundamental good sig noGlobals ad scopes j _ v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨_,P,q,_⟩ := m.means
    have e := v.snoc (b := b.mode) q ((q.candidate good).var k)
    have eq : Yuta.Metatheory.Sub.put (fun i => .var (i+(k+1))) (.var k) = fun i => .var (i+k) := by
      funext i
      cases i with
      | zero => simp [Yuta.Metatheory.Sub.put]
      | succ i => simp only [Yuta.Metatheory.Sub.put]; congr 1; omega
    rw [eq] at e
    exact e

theorem strongOver {g t a} (w : Formed d g) (j : Judges d g t a) : SN t := by
  obtain ⟨P,p,m⟩ := fundamental good sig noGlobals ad scopes j _ (w.valid good sig noGlobals ad scopes 0)
  have h := (p.candidate good).strong m
  rwa [show (fun i => Expr.var (i+0)) = fun i => .var i from rfl,idRun,id_eq] at h
end

#print axioms auditAdequate
end Yuta.Metatheory
