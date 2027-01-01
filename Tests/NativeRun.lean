import Yuta.Surface_Direct
import Tests.NativeSound

namespace Surface.Machine.Direct
open Yuta.Term Yuta.Admission Native Emission
variable {D : Fams}

/-- Preserving absence and the evaluation of one fragment suffices to
transport an entire module, including skipped slots and failures. -/
theorem environment_map {A B : Type}
    {ev : List (WithBody A) → Fragment → E (WithBody A)}
    {ev' : List (WithBody B) → Fragment → E (WithBody B)}
    {p : WithBody A → WithBody B} (empty : p .absent = .absent)
    (step : ∀ f g, (ev g f).map p = ev' (g.map p) f)
    (m : Yuta.Admission.Module D) (r : List Bool) :
    (environment m r ev).map (List.map p) = environment m r ev' := by
  unfold environment
  split
  · rename_i used
    clear used
    unfold loadEntries
    generalize m.items = is, m.entries = cs, m.stored = h
    induction h generalizing r with
    | nil => rfl
    | @cons is cs i c _ _ ih =>
      simp only [foldEntries]
      split
      · exact bindMap (ih _) fun g => bindMap (step c.fragment g) fun _ => rfl
      · exact bindMap (ih _) fun g => congrArg Except.ok
          (congrArg (fun v => v :: g.map p) empty)
  · rfl

end Surface.Machine.Direct

namespace Surface.Machine.Native
open Yuta.Term Yuta.Observation Yuta.Admission Emission
variable {D : Fams}

@[inline] def evaluate (n : Nat) (g : G) (f : Fragment) := run n g (f.build values)

def execute (m : Yuta.Admission.Module D) (roots : List Bool) (f : Fragment) (n : Nat) : E V := do
  let g ← Direct.environment m roots (evaluate n)
  evaluate n g f

/-- All depths, including failures and function-valued results. -/
theorem execute_eq (m : Yuta.Admission.Module D) (roots : List Bool) (f : Fragment) (n : Nat) :
    (Direct.evalProgram m roots f.code n).map pack = execute m roots f n :=
  bindMap (Direct.environment_map (ev := Direct.interpret n) (ev' := evaluate n)
    pack.eq_1 (fun c => ready c n) m roots) (ready f n)

theorem view_eq (d : Yuta.Term.Env) (n : Nat) (v : Value) :
    Machine.viewAt d n (pack v) = Machine.viewAt d n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | absent | fn => rw [pack]; rfl
    | pair l r x y =>
      cases l <;> cases r <;> simp [pack,Machine.viewAt,Machine.viewPair,ih]
    | node k j xs =>
      simp only [pack,Machine.viewAt,Machine.viewNode,List.zip_map_right,List.filter_map,
        List.mapM_map,Function.comp_def,Prod.map,ih,id_eq]

theorem view_execute (m : Yuta.Admission.Module D) (roots : List Bool) (f : Fragment)
    (d : Yuta.Term.Env) (n l : Nat) :
    (execute m roots f n >>= Machine.viewAt d l) =
      (Direct.evalProgram m roots f.code n >>= Machine.viewAt d l) := by
  rw [← execute_eq]
  cases Direct.evalProgram m roots f.code n with
  | error => rfl
  | ok v => exact view_eq d l v

#print axioms execute_eq
#print axioms view_execute
end Surface.Machine.Native

namespace Surface.Kernel
open Yuta.Term Yuta.Observation

/-- The executable projection of the same checked call. -/
def directAt (d : Kernel) (_whole : Yuta.Admission.Whole d.module.items) {t : Expr}
    (c : d.Call t) := Machine.Native.execute d.module c.roots c.fragment

theorem direct_view (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t : Expr} (c : d.Call t) (n l : Nat) :
    (d.directAt whole c n >>= Machine.viewAt d.families l) =
      (d.executeAt whole c n >>= Machine.viewAt d.families l) :=
  Machine.Native.view_execute d.module c.roots c.fragment d.families n l

/-- Lift a property of packed values to the actual executable, including
eventual success and agreement between different execution depths. -/
theorem direct_executes (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t : Expr} (c : d.Call t) {P : Machine.Native.V → Prop}
    (prove : ∀ x, Machine.Holds d.fams true x (d.module.scope.at_ (d.entry t)) →
      P (Machine.Native.pack x)) : Machine.Executes (d.directAt whole c) P := by
  have eq : d.directAt whole c =
      fun n => d.executeAt whole c n >>= fun x => .ok (Machine.Native.pack x) := by
    funext n
    rw [directAt,← Machine.Native.execute_eq]
    change (d.executeAt whole c n).map Machine.Native.pack = _
    cases d.executeAt whole c n <;> rfl
  rw [eq]
  exact (d.execute whole c).bind fun x hx => .of (prove x hx)

theorem direct_holds (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t : Expr} (c : d.Call t) {n v} (hit : d.directAt whole c n = .ok v) :
    ∃ w, Machine.Holds d.fams true w (d.module.scope.at_ (d.entry t)) ∧
      Machine.Native.pack w = v :=
  (d.direct_executes whole c (P := fun v => ∃ w, Machine.Holds d.fams true w
    (d.module.scope.at_ (d.entry t)) ∧ Machine.Native.pack w = v)
    fun w hw => ⟨w,hw,rfl⟩).answer hit

#print axioms direct_executes
#print axioms direct_holds
end Surface.Kernel
