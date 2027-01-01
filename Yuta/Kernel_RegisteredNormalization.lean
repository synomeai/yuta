import Yuta.Kernel_RegistryAudit
import Yuta.Kernel_Registered
import Yuta.Kernel_CanonicalHeads
import Yuta.Kernel_ComputeEnds
import Yuta.Kernel_EnvironmentFundamental

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

-- The environment audit supplies every premise about declared families.
namespace Yuta.Metatheory
open Yuta.Term Expr

section
variable {d : Env} {M N : Model} (good : M.Good) (sig : Signature d) (noGlobals : d.globals = [])
  (ad : Adequate d M) (scopes : RowScopes d) (same : M.known = N.known) (ext : Extends M N)
include good sig noGlobals ad scopes same ext

theorem smallOf {g a seen} (j : TypesWith Listed (asSig d) g a (.univ 0)) (v : Valid M (plug seen) g) :
    ∃ Q, Small N (Yuta.Term.subst seen a) Q := by
  have m := Logical.Member.universe (fundamental good sig noGlobals ad scopes j _ v)
  obtain ⟨_,Q,q⟩ := levelIff.mp m
  rw [runPlug] at q
  exact ⟨Q,q.mono (fun _ h => absurd h (Nat.not_lt_zero _))
    fun k h => ⟨same ▸ h,(ext k (same ▸ h)).2.1.symm,(ext k (same ▸ h)).2.2.symm⟩⟩

theorem rowOK {key f} (ix : M.index key = Args (Small N) [] (f.indices.map Binder.index))
    (tel0 : TelOK (Small N) [] (f.indices.map Binder.index))
    (cl : scopedTel 0 (f.indices.map Binder.index) = true)
    {r fs g seen} (t : RowTyped d key f r g fs) (v : Valid M (plug seen) g) :
    RowOK (Small N) (M.data key) (M.index key) r seen fs := by
  have indices : ∀ {g seen zs}, Inst d g [] (f.indices.map Binder.index) zs → Valid M (plug seen) g →
      M.index key (zs.map (Yuta.Term.subst seen)) := by
    intro g seen zs j v
    have a := Logical.arguments (fundamental good sig noGlobals ad scopes) j _ v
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

theorem adequatePrior {fs : Yuta.Typing.Ordered.Entries} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) :
    ∀ {d : Env}, d.families = fs → ∀ {M : Model}, M.Good → Extends M (model fs) → ∀ k f, family d k = .ok f → FamilyOK M k f (model (prior fs k)) := by
  induction fs with
  | nil => intro d e M _ _ key f h; simp [family,e] at h
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    obtain ⟨old,fresh,idx,rows⟩ := reg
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
        have := sc.1; simp only [familyScoped,Bool.and_eq_true] at this; exact this.1
      -- Universes over the older families only, contexts over all of them.
      let W : Model := {M with known := (model fs).known}
      have wg : W.Good := ⟨good.candidate,good.stable,good.index⟩
      have we : Extends W (model fs) := fun k h => ⟨h,(older k h).2⟩
      let d₀ : Env := {families := fs}
      have closed0 : d₀.scoped = true := by simp [Env.scoped,d₀,sc.2]
      have ad : Adequate d₀ W := fun k g h => ⟨_,ih old sc.2 (d := d₀) rfl wg we k g h⟩
      have ok0 : ∀ s, Valid W s [] := fun _ _ _ h => by simp at h
      have t := Logical.Unary.telescope idx (ok0 (plug []))
        (smallOf (N := model fs) wg (signature closed0) rfl ad (rowScopes closed0) rfl we) (smallMeans we)
      simp only [prior,ite_true]
      exact ⟨modelGood fs,older,kn,data.symm,index.symm,t,fun row m =>
        rowOK (M := W) (N := model fs) wg (signature closed0) rfl ad (rowScopes closed0) rfl we index.symm t cl (rows row m) (ok0 _)⟩
    · have l : family {d with families := fs} k = .ok f' := by
        rw [← found]
        have : (k == key) = false := by simpa using eq
        simp [family,e,List.lookup_cons,this]
      simpa only [prior,ite_eq_right eq] using ih old sc.2 (d := {d with families := fs}) rfl good older k f' l

theorem adequate {fs : Yuta.Typing.Ordered.Entries} (reg : Registered fs)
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

theorem Formed.valid {g} (h : Formed d g) : ∀ k, Valid M (fun i => .var (i+k)) g := 
  Logical.Unary.formed h fun j v => by
    have m := Logical.Member.universe (fundamental good sig noGlobals ad scopes j _ v)
    obtain ⟨_,_,p,_⟩ := m.means
    exact ⟨_,p,p.candidate good⟩

theorem strongOver {g t a} (w : Formed d g) (j : TypesWith Listed (asSig d) g t a) : SN t := by
  obtain ⟨P,p,m⟩ := fundamental good sig noGlobals ad scopes j _ (w.valid good sig noGlobals ad scopes 0)
  have h := (p.candidate good).strong m
  rwa [show (fun i => Expr.var (i+0)) = fun i => .var i from rfl,idRun,id_eq] at h
end

#print axioms auditAdequate
end Yuta.Metatheory
