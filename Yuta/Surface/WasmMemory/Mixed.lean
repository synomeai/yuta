import Yuta.Surface.WasmMemory.MixedStep
import Yuta.Surface.WasmMemory.Reset
import Yuta.Surface.WasmMemory.Progress
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

-- Both direct edge forms stay in the worker array. Indirect worker
-- edges use the separately checked projection interpreter.
theorem call_target {sg a extra} (inv : m.w.Inside m.p i s
    (.ins (.call ds j args)::l) sg a ns extra) : ∃ callee, m.w.fns[j]?.join = some callee := by
  obtain ⟨constants,words,_,_,code,res⟩ := inv.assigned
  obtain ⟨callee,_,_,hit,_⟩ := site (extra := extra) code rfl constants words res inv.safe.1
    (front inv.backed)
  exact ⟨_,hit⟩

theorem tail_target {sg a extra last req} (c : Checked m)
    (inv : m.w.Inside m.p i s [.last last] sg a ns extra) (fin : Finish s last (.tail req)) :
    req.indirect = false ∧ ∃ callee, m.w.fns[req.id]?.join = some callee := by
  obtain ⟨direct,callee,hit,_⟩ := Workers.Inside.close c.table inv fin
  exact ⟨direct,_,hit⟩

theorem separated {sg ss spent}
    (boundary : m.w.FromBorrow i h vs sg m.w.dataLayout (m.env i) ns ss)
    (tuple : Tuple (layout m.w.defs) h.start ns (sg.args.map erased) vs spent) :
    ∀ x ∈ spent, ∀ y ∈ ss, x.ptr ≠ y.ptr :=
  disjoint boundary.backed (tuple_private tuple) tuple.present boundary.shared boundary.publicCells

theorem sound {scope} (c : CheckedOn m scope) (n : Nat) : SafeAt m scope n := by
  induction n with
  | zero =>
    intro pt h ns ks _
    simp only [OK,Eval]
    exact ⟨⟨_,rfl⟩,by rintro _ rfl; exact ⟨(by intro _ e; cases e),(by intro e; cases e)⟩⟩
  | succ n ih =>
    intro pt h ns ks ready
    cases ready with
    | @plain i h ns vs f allow hit ordinary world small reg typed cap first =>
      obtain ⟨code,fuel,ok⟩ := c.plain i f allow hit ordinary
      have a := Borrow.install code world small typed cap
      have eq : (Borrow.start (m.w.body i) h vs).heap = h := (assign_eq _ _ _).1
      have ready := ih (.running hit ordinary a (by rw [eq]; exact reg) ok
        (by rw [eq]; exact first))
      simpa only [OK,Eval,ordinary,eq] using ready
    | worker boundary tuple old back eq hit fixed small given =>
      have input : m.w.Input _ _ _ _ _ _ [] :=
        ⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
        by simpa using boundary.backed,tuple,old.linear⟩
      obtain ⟨out,ev,le,full,_⟩ := Workers.progress_shared c.table (.inr c.forward) c.valid
        input boundary.shared boundary.publicCells boundary.locals (n+1)
      simp only [OK,Eval,boundary.decl]
      refine ⟨⟨out,ev,le,full⟩,?_⟩
      rintro value ⟨run,_⟩
      apply unpublish back
      rw [← eq]
      exact result (m := m) c.table c.forward c.valid boundary tuple old c.project hit c.closed
        (fun j g sg decl copy => by
          obtain ⟨_,_,res,_,known⟩ := c.copy j g sg decl copy
          exact ⟨res,known⟩) fixed small given run
    | running hit ordinary inside reg ok first =>
      obtain ⟨Γ,a,code⟩ := inside
      simpa only [OK,Eval] using step c ih hit ordinary reg a code ok first

-- The host may hand over a heap before the public prologue updates entry.
structure HostArgs (m : Image) (i : Nat) (f : IR.Sig) (h : Heap) (ns : Bank) (vs : List Value) : Prop where
  decl : m.D.signatures[i]? = some f
  role : f.role = .entry
  plain : m.w.fns[i]?.join = none
  world : World h ns
  allLive : ∀ p w, Live h p w → ∃ x ∈ ns, x.ptr = p ∧ x.width = w
  small : Small m.D h.start
  reg : Reg m h
  typed : Values m.D h.start ns f.args vs

structure Host (m : Image) (i : Nat) (f : IR.Sig) (h : Heap) (ns : Bank) (vs : List Value) :
    Prop extends HostArgs m i f h ns vs where
  entry : h.entry = h.top

def Preserved (h t : Heap) :=
  (∀ q, q < h.base → t.mem q = h.mem q) ∧
  ∀ p w, Live h p w → Live t p w ∧ t.epoch p = h.epoch p ∧
    ∀ i < w, t.mem (addr p i) = h.mem (addr p i)

theorem HostArgs.preserved (host : HostArgs m i f h ns vs) (g : Growth h ns t bs) :
    Preserved h t := by
  refine ⟨g.frame.table,?_⟩
  intro p w live
  obtain ⟨x,mem,rfl,rfl⟩ := host.allLive p w live
  exact g.immutable host.world.back mem

-- At the host boundary an ordinary answer additionally preserves every
-- previously live cell, including those outside the program's arguments.
def Result (D : Schema) (h : Heap) (ns : Bank) (ks : List IR.Kind) (out : Workers.Outcome) :=
  match out with
  | .error _ => Borrow.Answer D h ns ks out
  | .ok (t,_) => Preserved h t ∧ Borrow.Answer D h ns ks out

theorem programOn {scope : Scope} (c : CheckedOn m scope) (allow : scope.has i = true) (host : Host m i f h ns vs) (n : Nat) :
    OK (Eval m n (.enter i h vs)) (Result m.D h ns f.result) := by
  have ok := sound c n (.plain allow host.decl host.plain host.world host.small host.reg host.typed
    (fun e => False.elim (by rw [host.role] at e; contradiction)) (fun _ => host.entry))
  refine ⟨ok.1,fun out ev => ?_⟩
  have ans := ok.2 out ev
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨u,ys⟩ := pair
    obtain ⟨bs,g,v⟩ := ans
    exact ⟨host.preserved g,bs,g,v⟩

theorem program (c : Checked m) (host : Host m i f h ns vs) (n : Nat) :
    OK (Eval m n (.enter i h vs)) (Result m.D h ns f.result) :=
  programOn c rfl host n

theorem HostArgs.entered (a : HostArgs m i f h ns vs) : Host m i f (enter h) ns vs := by
  refine ⟨⟨a.decl,a.role,a.plain,⟨enter_good a.world.good,⟨a.world.back.unique,?_⟩⟩,
    a.allLive,a.small,a.reg,a.typed⟩,rfl⟩
  intro x mem
  have r := a.world.back.valid x mem
  exact ⟨r.live,r.gen,fun priv ge => r.internal priv (Nat.le_trans a.world.good.floor ge),r.words⟩

theorem from_host (c : Checked m) (args : HostArgs m i f h ns vs) (n : Nat) :
    OK (Eval m n (.enter i (enter h) vs)) (Result m.D (enter h) ns f.result) :=
  program c args.entered n

theorem fresh_not_shared {ts : Pool.Types} {a b z : Pool.Facts} {v tag key xs row ys}
    (made : Pool.scan ts a (.set v (.make (.const tag :: xs) (some key))) = .ok b)
    (slot : (none,Operand.var v) ∈ row.zip ys) : Pool.move ts.defs b row ys ≠ .ok z := by
  intro moved
  have scalar := none_is_scalar moved slot
  simp only [Pool.scan,Pool.Facts.bind] at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  simp only [Bind.bind,Except.bind] at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  cases made
  simp [Pool.Facts.scalar] at scalar

theorem cold {count bytes sizes image}
    (eq : h = initial count bytes sizes image) (fits : h.pages ≤ 65536)
    (decl : m.D.signatures[i]? = some f) (role : f.role = .entry) (plain : m.w.fns[i]?.join = none)
    (small : Small m.D h.start) (reg : Reg m h) (typed : Values m.D h.start [] f.args vs) :
    Host m i f h [] vs := by
  subst h
  exact ⟨⟨decl,role,plain,⟨initial_good _ _ _ _ fits,by constructor <;> simp⟩,
    (by simp [Live,initial]; intros; omega),small,reg,typed⟩,rfl⟩

theorem restart {ys} (host : Host m i f h ns vs) (aligned : h.base % 8 = 0)
    (result : Result m.D h ns f.result (.ok (t,ys))) (typed : Values m.D h.start [] f.args vs) :
    Host m i f (reset t) [] vs := by
  obtain ⟨_,bs,g,_⟩ := result
  have good := g.good
  have fits : ImageFits t := ⟨good.start,good.table,by rw [g.frame.base]; exact aligned,
    Nat.le_trans good.entry (Nat.le_trans good.floor good.room),good.bound⟩
  refine ⟨⟨host.decl,host.role,host.plain,⟨reset_good fits,by constructor <;> simp⟩,
    (by simp [Live,reset]; intros; omega),?_,?_,?_⟩,rfl⟩
  · simpa only [reset,g.start] using host.small
  · simpa only [Reg,Workers.Registered,reset,g.start,g.sizes] using host.reg
  · simpa only [reset,g.start] using typed

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
