import CommonIntro

/-! One certificate. Running an already compiled output never invokes the checker. -/
namespace Fused
open UK2 UK3 CommonStep Yuta.Memory Arena

def Output.run (o : Output) (d : Surface.Kernel) (fuel : Nat) :=
  CommonStep.Machine.run (Live.retire d.fams.sig) o.program fuel

variable {d : Surface.Kernel} {x a : Expr} {o : Output}

theorem run_eq (h : compile d x a = some o) (n : Nat) :
    o.run d n = CommonStep.Machine.execute d x a n := by
  unfold CommonStep.Machine.execute Fused.execute Fused.evaluate
  rw [h]; rfl

theorem projections (h : compile d x a = some o) :
    Valid d x a o ∧
    Direct.compile d x a = some o.program ∧
    o.order () = M1.Direct.body (.eval [] (Generate.Entry d x)) ∧
    (∀ n, o.compute n = CommonStep.Kernel.compute n (Generate.Entry d x)) ∧
    (∀ sn, o.normalize () = CommonStep.Total.nf (Generate.Entry d x) sn) ∧
    (∀ n, o.run d n = Conserve.execute d x a n) := by
  have c := (certified h).2.2
  refine ⟨c,by rw [← compile_eq,h]; rfl,c.schedule,?_,?_,?_⟩
  · intro n; rw [CommonStep.Kernel.compute_eq]; exact c.bounds n
  · intro sn; rw [CommonStep.Total.nf_eq]; exact c.normal sn
  · intro n; rw [run_eq h,CommonStep.Machine.execute,agreement]

theorem strongOf (h : compile d x a = some o) : SN (Generate.Entry d x) :=
  d.log.tabled.table.2.ready.strong
    (d.module.eq ▸ d.module.known : OneContext.Known d.fams (OneContext.scope d.module.items)).formed
    (certified h).2.2.inferred

-- Independent of which storage policy realizes the typed path.
theorem normalOfCompute {n nf} (h : compile d x a = some o)
    (done : CommonStep.Kernel.compute n (Generate.Entry d x) = .ok nf) :
    nf = o.normalize () := by
  have sn := strongOf h
  rw [CommonStep.Kernel.compute_eq] at done
  exact (M1.Total.agrees sn done).symm.trans ((certified h).2.2.normal sn).symm

-- Both termination claims are eventual, with independent bounds.
theorem eventual (h : compile d x a = some o) :
    (∃ k, ∀ m ≥ k, o.compute m = .ok (o.normalize ())) ∧
    (∃ s v n, ∀ m ≥ n, o.run d m = some (s,v)) := by
  obtain ⟨whole,accepted,c⟩ := certified h
  have sn := strongOf h
  obtain ⟨k,y,ok⟩ := Compute.ends sn
  refine ⟨⟨k,fun m ge => ?_⟩,?_⟩
  · rw [c.bounds,c.normal sn,M1.Total.agrees sn (ok m ge)]
    exact ok m ge
  · simp only [run_eq h]
    exact (CommonStep.terminates d x a).mpr ⟨whole,accepted⟩

-- Even early success has the same meaning, with the actual returned store.
theorem joint {s v n} (h : compile d x a = some o) (hit : o.run d n = some (s,v)) :
    Conserve.Scoped s v ∧
    ∃ w u tree hist, ∃ (b : Book), ∃ f,
      Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) tree u ∧
      tree.lower.program = o.program ∧ Star (Generate.Entry d x) w ∧ Star w (o.normalize ()) ∧
      Live.ResultOf d.fams.sig o.program s v w ∧
      Live.Sound ⟨hist,[⟨linear,v⟩],[]⟩ s ∧
      Conserve.Conserved o.program hist (shareAt d.fams.sig b.ty) f ∧
      Origins b hist (shareAt d.fams.sig b.ty) f := by
  rw [run_eq h] at hit
  obtain ⟨sc,out,w,sn,u,tree,hist,b,f,gen,sp,paid,code,red,last,_,_,_,res,sound,law,orig⟩ :=
    CommonStep.evaluated hit
  cases Option.some.inj (gen.symm.trans h)
  rw [(projections gen).2.2.2.2.1 sn]
  exact ⟨sc,w,u,tree,hist,b,f,sp,paid,code,red,last,res,sound,law,orig⟩

#print axioms projections
#print axioms eventual
#print axioms joint
end Fused

namespace Fused.Order
open UK2 Yuta.Memory M1.Direct
-- Request order is observable before normalization returns any value.
theorem pairPlan (a x y : Expr) :
    body (.eval [] (.pack a x y)) =
      .ask (.eval [] a) (fun s =>
        .ask (.eval [] x) (fun l =>
          .ask (.eval [] y) (fun r => .done (.pair s l r)))) := rfl

theorem appPlan (f x : Expr) :
    body (.eval [] (.app f x)) = .ask (.eval [] f) (fun v =>
      .ask (.eval [] x) (fun w => Val.call ev v w)) := rfl

-- The machine pushes retained fields in reverse order. Its left value
-- will be on top when the constructor consumes the operands.
theorem pairCode (l r : Frag) (b c : YutaUsage.Grant) (g : Yuta.Memory.Env) (bs : Blocks) :
    ((Frag.make (.pack b c) [l,r]).code g).run bs =
      let (right,bs') := (r.code (Frag.shift 0 g)).run bs
      let (left,bs'') := (l.code (Frag.shift 1 g)).run bs'
      (right ++ left ++ [.pack b c],bs'') := by
  rfl

theorem appCode (f x : Frag) (g : Yuta.Memory.Env) (bs : Blocks) :
    ((Frag.call f [x]).code g).run bs =
      let (arg,bs') := (x.code (Frag.shift 0 g)).run bs
      let (fn,bs'') := (f.code (Frag.shift 1 g)).run bs'
      (arg ++ fn ++ [.app],bs'') := by
  rfl
end Fused.Order

namespace Fused.Order
open UK2 UK3 M1.Direct
-- This stronger local statement includes open terms, moved under arbitrarily
-- many binders. A plan equality compares continuations for every reply.
theorem atContext (t : Expr) (r : Renaming) (g : List Val) :
    CommonStep.Kernel.layer ev M1.Direct.branch g (run (sub r) t) = body (.eval g (run (sub r) t)) := by
  rw [CommonStep.Kernel.layer_eq]; rfl

#print axioms atContext
#print axioms pairPlan
#print axioms pairCode
#print axioms appPlan
#print axioms appCode
end Fused.Order
