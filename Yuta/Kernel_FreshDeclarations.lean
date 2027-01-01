import Yuta.Kernel_OrderedDeclarations
import Yuta.Kernel_Declared
import Yuta.Kernel_EnvironmentSubstitution

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! Reserve the parameter checker’s hole name by an injective change of
family names. Only proofs use this translation. -/
namespace Yuta.Metatheory
open Yuta.Term Expr

theorem Red.act {θ : SigMap} (cl : θ.Closed) {t u} (h : Red t u) :
    Red (θ.act t) (θ.act u) := by
  induction h with
  | beta => rw [SigMap.actSub cl]; simp only [SigMap.act,List.map_cons,List.map_nil]; exact .beta
  | pair => rw [SigMap.actSub cl]; simp only [SigMap.act,List.map_cons,List.map_nil]; exact .pair
  | iota a b c =>
    rw [SigMap.actApps,SigMap.actInputs]
    simp only [SigMap.act]
    exact .iota (by simp [a]) b (by simpa using c)
  | fam _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .fam ih
  | intro _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .intro ih
  | elimB _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .elimB ih
  | _ => simp only [SigMap.act]; constructor; assumption

end Yuta.Metatheory

namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

private def shift : SigMap := {fam := fun k => "#" ++ k}
private theorem closed : shift.Closed := fun _ _ => runGlobal _ _
private def shape (f : Family) : Family := ⟨f.indices.map shift.act,f.rows.map shift.row⟩
private def rename (fs : Entries) : Entries :=
  fs.map fun x => (shift.fam x.1,x.2.1,shape x.2.2)

private theorem lookup (fs : Entries) (k : String) :
    (rename fs).lookup (shift.fam k) = (fs.lookup k).map fun x => (x.1,shape x.2) := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    obtain ⟨l,b,f⟩ := x
    simp only [rename,List.map_cons,List.lookup_cons] at ih ⊢
    have e : (shift.fam k == shift.fam l) = (k == l) := by
      apply Bool.eq_iff_iff.mpr; simp [shift]
    rw [e]
    cases k == l <;> simp [ih]

private theorem fresh (fs : Entries) : (rename fs).lookup self = none := by
  apply List.lookup_eq_none_iff.mpr
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  simp [shift,self]

private theorem scopes {fs : Entries} (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) :
    (rename fs).all (fun x => familyScoped x.1 x.2.2) = true := by
  rw [List.all_eq_true] at sc ⊢
  intro x hx
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
  exact Yuta.Admission.Many.scopedAct closed (sc y m)

variable {d : Env}
private def target (d : Env) : Env := {families := rename d.families}
private theorem sends (no : d.globals = []) :
    Yuta.Metatheory.Sends d (target d) (fun _ => false) shift := by
  refine ⟨closed,by simp [no],?_⟩
  intro k f a
  obtain ⟨b,h⟩ := family_iff.mp a
  exact ⟨shape f,family_iff.mpr ⟨b,by simp [target,lookup,h]⟩,rfl,rfl⟩

section
variable (no : d.globals = []) (sc : d.families.all (fun x => familyScoped x.1 x.2.2) = true)
include no sc

private theorem typed {g t a} (h : TypesWith Listed (asSig d) g t a) :
    TypesWith Listed (asSig (target d)) (g.map shift.binder) (shift.act t) (shift.act a) :=
  (sends no).typed (Yuta.Metatheory.signature (by simpa [target,Env.scoped] using scopes sc)) h (avoidsNone t)

private theorem args {g bs xs seen} (j : Inst d g seen bs xs) :
    Inst (target d) (g.map shift.binder) (seen.map shift.act) (bs.map shift.binder) (xs.map shift.act) := by
  induction bs generalizing xs seen with
  | nil => cases j; exact .nil
  | cons _ _ ih =>
    cases j with
    | cons h r => exact .cons (by simpa only [SigMap.actSub closed] using! typed no sc h) (ih r)

private theorem index {g xs} (j : IndexTyped d g xs) :
    IndexTyped (target d) (g.map shift.binder) (xs.map shift.act) := by
  induction xs generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨by simpa only [SigMap.act] using! typed no sc j.1,ih j.2⟩

private theorem fields {k f res g fs} (j : RowTyped d k f res g fs) :
    RowTyped (target d) (shift.fam k) (shape f) (res.map shift.act) (g.map shift.binder) (fs.map shift.field) := by
  have ix : (f.indices.map Binder.index).map shift.binder = (shape f).indices.map Binder.index := by
    simp [shape,List.map_map,Function.comp_def,SigMap.binder,Binder.index]
  induction fs generalizing g with
  | nil => simpa only [ix] using! args no sc j
  | cons a fs ih =>
    cases a with
    | stored b => exact ⟨by simpa only [SigMap.act] using! typed no sc j.1,ih j.2⟩
    | child m xs =>
      refine ⟨by simpa only [ix] using! args no sc j.1,?_⟩
      simpa only [List.map_cons,SigMap.binder,SigMap.act] using! ih j.2
end

private theorem registry {fs : Entries} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) : Registered (rename fs) := by
  induction fs with
  | nil => trivial
  | cons a fs ih =>
    obtain ⟨k,b,f⟩ := a
    obtain ⟨old,new,ix,rows⟩ := reg
    have prev := (Bool.and_eq_true _ _ |>.mp sc).2
    refine ⟨ih old prev,?_,index (d := {families := fs}) rfl prev ix,?_⟩
    · change (rename _).lookup (shift.fam k) = none
      rw [lookup,new]; rfl
    · intro r hr
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp hr
      exact fields (d := {families := fs}) rfl prev (rows u m)

/-- A single change of names serves all contexts and all judgments of the
signature, even if the old checker accepted a family named self. -/
theorem translation (no : d.globals = []) (reg : Registered d.families)
    (sc : d.families.all (fun x => familyScoped x.1 x.2.2) = true) :
    ∃ (θ : SigMap) (e : Sig), θ.Closed ∧ Declared e ∧
      ∀ {g t a}, TypesWith Listed (asSig d) g t a → Types e (g.map θ.binder) (θ.act t) (θ.act a) :=
  ⟨shift,_,closed,declared (registry reg sc) (scopes sc) (fresh _),
    fun h => types (d := target d) rfl (typed no sc h)⟩

theorem strongRegistered (no : d.globals = []) (reg : Registered d.families)
    (sc : d.families.all (fun x => familyScoped x.1 x.2.2) = true)
    {g t a} (w : Yuta.Metatheory.Formed d g) (j : TypesWith Listed (asSig d) g t a) : SN t := by
  obtain ⟨θ,e,cl,ok,send⟩ := translation no reg sc
  have ctx : Yuta.Typing.Formed e (g.map θ.binder) :=
    w.map fun h => by simpa only [SigMap.act,SigMap.binder] using! send h
  exact SN.reflect θ.act (Red.act cl) (Yuta.Typing.strong ok ctx (send j))

#print axioms strongRegistered
end Yuta.Typing.Ordered
