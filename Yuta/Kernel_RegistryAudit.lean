import Yuta.Kernel_Registered
import Yuta.Kernel_EnvironmentJudgment

-- Syntactic evidence from the checker, independent of the semantic model.
namespace Yuta.Metatheory
open Yuta.Term Expr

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
  have sig : Yuta.Typing.Ordered.signature d.families = Yuta.Typing.Ordered.asSig d := by
    simp [Yuta.Typing.Ordered.asSig,h,Yuta.Typing.Ordered.signature]
  refine ⟨⟨old,by simpa using dup,?_,?_⟩,rfl⟩ <;> rw [sig]
  · refine indexLoop (I := fun _ => True) ?_ trivial ix
    intro a g r z _
    simp only [bindOK,pureOK] at z
    obtain ⟨_,i,_,e,rfl⟩ := z
    exact ⟨convert (sound d _ i) e,trivial,rfl⟩
  · apply rowLoop rs
    intro row _ _ hrow
    simp only [bindOK,pureOK,discardOK] at hrow
    obtain ⟨_,fs,_,⟨_,r⟩,rfl⟩ := hrow
    refine ⟨fieldLoop ?_ fs (arguments (sound d _) r),_,rfl⟩
    intro a g r z
    cases a <;> simp only [bindOK,pureOK,discardOK] at z
    · obtain ⟨_,i,_,e,_,_,rfl⟩ := z
      exact ⟨convert (sound d _ i) e,rfl⟩
    · obtain ⟨_,⟨_,i⟩,_,_,rfl⟩ := z
      exact ⟨arguments (sound d _) i,rfl⟩

-- Replay the successful declarations once, carrying a property of each prefix.
theorem auditFold {d : Env} {closed} (ok : d.audit closed = .ok ()) (P : Env → Prop)
    (base : P {})
    (step : ∀ {e : Env} {k b f out}, e.globals = [] → P e → familyScoped k f = true →
      (b = true → storedSafe e.data (f.rows.flatMap Row.fields) = .ok ()) →
      registerFamily e k f b = .ok out → P {e with families := (k,b,f)::e.families, data := if b then k::e.data else e.data}) :
    P {d with globals := []} ∧ Registered d.families ∧
      forIn d.families.reverse ({} : Env) declareOne = .ok {d with globals := []} := by
  have loop {e out : Env} {xs : Yuta.Typing.Ordered.Entries}
      (no : e.globals = []) (reg : Registered e.families) (prev : P e)
      (sc : ∀ x ∈ xs, familyScoped x.1 x.2.2 = true)
      (run : forIn xs e declareOne = .ok out) :
      out.globals = [] ∧ out.families = xs.reverse ++ e.families ∧ Registered out.families ∧ P out := by
    induction xs generalizing e with
    | nil =>
      simp only [List.forIn_nil,pureOK] at run
      cases run
      exact ⟨no,rfl,reg,prev⟩
    | cons x xs ih =>
      obtain ⟨k,b,f⟩ := x
      rw [List.forIn_cons,bindOK] at run
      obtain ⟨r,a,tail⟩ := run
      have info : ∃ v, registerFamily e k f b = .ok v ∧
          (b = true → storedSafe e.data (f.rows.flatMap Row.fields) = .ok ()) ∧
          r = .yield {e with families := (k,b,f)::e.families, data := if b then k::e.data else e.data} := by
        unfold declareOne at a
        cases b with
        | false =>
          simp only [Bool.false_eq_true,ite_false,bindOK,pureOK,declare] at a
          obtain ⟨_,q,rfl⟩ := a
          obtain ⟨_,rfl⟩ := registerTyped no q reg false
          exact ⟨_,q,by simp,rfl⟩
        | true =>
          simp only [ite_true,declareData,bindOK,pureOK] at a
          obtain ⟨_,⟨_,q,_,safe,rfl⟩,rfl⟩ := a
          obtain ⟨_,rfl⟩ := registerTyped no q reg true
          exact ⟨_,q,fun _ => safe,rfl⟩
      obtain ⟨v,q,safe,rfl⟩ := info
      have h := step no prev (sc _ (List.mem_cons_self ..)) safe q
      obtain ⟨g,fs,valid,p⟩ := ih (e := {e with families := (k,b,f)::e.families, data := if b then k::e.data else e.data}) no (registerTyped no q reg b).1 h
        (fun x m => sc x (List.mem_cons_of_mem _ m)) tail
      exact ⟨g,by simp [fs],valid,p⟩
  have sc := (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  unfold Env.audit at ok
  obtain ⟨_,h,_⟩ := bindOK.mp ok
  unfold Env.rebuild at h
  split at h
  · obtain ⟨p,run,h⟩ := bindOK.mp h
    simp only at h
    split at h
    · rename_i sameData
      obtain ⟨g,fs,reg,v⟩ := loop (e := {}) (xs := d.families.reverse) rfl trivial base
        (fun x m => List.all_eq_true.mp sc x (List.mem_reverse.mp m)) run
      simp only [List.reverse_reverse,List.append_nil] at fs
      have eq : p = {d with globals := []} := by
        have data := eq_of_beq sameData
        cases p
        simp_all only
      subst p
      exact ⟨v,reg,run⟩
    · contradiction
  · contradiction

theorem auditRegistered {d : Env} {closed} (ok : d.audit closed = .ok ()) : Registered d.families :=
  (auditFold ok (fun _ => True) trivial (by intros; trivial)).2.1

/-- The declarations visible when the named family was introduced. -/
def prior : Yuta.Typing.Ordered.Entries → String → Yuta.Typing.Ordered.Entries
  | [], _ => []
  | (k,_,_) :: fs, key => if key = k then fs else prior fs key

end Yuta.Metatheory
