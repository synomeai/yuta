import CommonStep

/-! Local computation laws and their provenance in an accepted program. -/
namespace CommonStep
open UK2 UK3 Yuta.Memory Yuta.Memory.Model Arena
open YutaUsage (Grant)

-- The choice of runtime fields is the support of the runtime weight.
theorem live_weight (m : Grant) : m.live = true ↔ m.weight.get 1 ≠ 0 := by
  rw [YutaUsage.Grant.runtime_eq]; simp [YutaUsage.Grant.live]

theorem paid_width {d g ms xs es u} (p : PaidArgs d g ms xs es u) :
    xs.length = ms.length ∧ es.lower.length = (ms.filter Grant.live).length ∧
    Mask u es.reads := by
  refine ⟨?_,?_,p.tracks⟩
  all_goals
    induction p using PaidArgs.rec
      (motive_1 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ => True) <;>
      first | trivial | simp_all [Trees.lower]

namespace Kernel
variable {M : Type → Type} [Monad M] (ev : Ev M) (br : Br M)

theorem beta (k m a t g x) :
    call ev (make (.lam m (k,a,t) g)) x = ev (x::g) t := by
  simp [call,view_make,expose,introduce,reduce]

theorem pair_beta (s x y g motive body) :
    unpack ev g motive body (make (.pack s x y)) = ev (y::x::g) body := rfl

theorem node_beta {k j xs g p motive bs arm bits}
    (hit : bs[j]? = some arm) (route : p[j]? = some bits)
    (len : List.length bits = List.length xs) :
    branch ev br g k p motive bs (make (.intro k j xs)) =
      (do Val.feed (call ev) (br g k p motive bs) (← ev g arm) (xs.zip bits)) := by
  simp [branch,view_make,expose,introduce,reduce,hit,route,len]
end Kernel

namespace Machine
open Arena.Pop

def kind : Inputs → Kind :=
  introduce (fun _ => ()) (fun _ _ => ()) (fun m j _ => .fn m j)
    (fun _ _ => .pair) (fun k j _ => .node k j)

def modes : Inputs → List Grant :=
  introduce id (fun l r => [l,r]) (fun _ _ => id) (fun _ => id) (fun _ _ => id)

def instruction : Inputs → Op :=
  introduce id Prod.mk Op.closure (fun _ z => .pack z.1 z.2) Op.intro

theorem build_rule (i : Inputs) : Model.Build (instruction i) (kind i) (modes i) := by
  cases i <;> constructor

def fields (xs : List Slot) (ms : List Grant) := paint (ms.filter Grant.live) xs

theorem view_make (i : Inputs) (a : Store) (xs : List Slot) (ops : List Op) :
    (sparse.get (make sparse a xs ops i).store a.next).map (fun r => view r.2 r.1) =
      some (expose (fields xs) (fun l r => fields xs [l,r]) id i) := by
  cases i <;> simp [make,introduce,expose,Arena.build,sparse,Pop.push,Pop.get, view,fields]

-- Works even for an arbitrary continuation under the temporary arguments.
theorem build_step {S : Type} (st : Storage S) (bs : Blocks) (a : S) (ops : List Op)
    {args : List Slot} (rest : List Slot) (i : Inputs)
    (len : args.length = ((modes i).filter Grant.live).length) :
    step st bs ⟨a,args ++ rest,instruction i :: ops⟩ =
    some ⟨st.push a (kind i,fields args (modes i)),⟨linear,.ptr (st.fresh a)⟩::rest,ops⟩ := by
  have h : step st bs ⟨a,args ++ rest,instruction i :: ops⟩ =
      some (Arena.build st a (args ++ rest) ops (kind i) (modes i)) := by cases i <;> rfl
  rw [h]
  simp only [Arena.build,fields,paint_append len,← len,List.drop_left]

-- Two raw instructions. The allocation remains in the store.
open scoped CommonStep.Machine.Rules in
theorem build_use (a : Store) (bs : Blocks) (ops : List Op) (i : Inputs)
    {args rest ys op body} (len : List.length args = ((modes i).filter Grant.live).length)
    (use : Model.Use bs op (kind i) (fields args (modes i)) rest ys body) :
    (step sparse bs ⟨a,args ++ rest,instruction i :: op :: ops⟩).bind (step sparse bs) =
      some ⟨Pop.push a (kind i,fields args (modes i)),ys,body ++ ops⟩ := by
  rw [build_step sparse bs a _ rest i len]
  generalize kind i = k at *
  generalize fields args (modes i) = fs at *
  cases use <;> simp [step_eq,Arena.dispatch,sparse,Pop.push,Pop.get, *]
end Machine

-- This observation refers to source values. For a pair or a node the
-- original arity includes erased operands. For a function it is the
-- binder mode that survives normalization, not the closure layout.
def FitsIntro : Machine.Inputs → Expr → Prop
  | .lam m _ _,.lam _ n _ _ => m = n
  | .pack ..,.pack .. => True
  | .intro k j ms,.intro l tag xs => k = l ∧ j = tag ∧ ms.length = xs.length
  | _,_ => False

theorem fits_star {i t u} (h : FitsIntro i t) (path : Star t u) : FitsIntro i u := by
  induction path with
  | refl => exact h
  | cons step _ ih =>
    apply ih
    cases step <;> cases i <;> simp only [FitsIntro] at * <;>
      first | contradiction | assumption | (rename_i ps _ _ _ _; rw [← Pars.size ps]; exact h)

theorem field_modes {b ms fs xs} (h : FieldsAt b ms fs xs) :
    fs.map Slot.mode = ms.filter Grant.live ∧ ms.length = xs.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | skip off _ ih => simp [off,ih.1,ih.2]
  | keep on _ _ ih => simp [on,ih.1,ih.2]

-- Recover the introduction descriptor for a real allocation from the
-- existing typed provenance. No descriptor is stored by the evaluator.
theorem from_source {s b o t p k} (src : Source s b o t) (shape : Shape p o k) :
    ∃ i : Machine.Inputs, Machine.kind i = k ∧ FitsIntro i t ∧
      o.slots.map Slot.mode = (Machine.modes i).filter Grant.live := by
  cases src with
  | @fn m A src body calls σ g u caps maps paid fits stock clear required =>
    cases shape
    rename_i idx _
    refine ⟨.lam m idx ((caps.filterMap id).map Slot.mode),rfl,rfl,?_⟩
    apply Eq.symm
    apply (paintSame (caps.filterMap id) ?_).1
    intro x mem
    obtain ⟨opt,h,eq⟩ := List.mem_filterMap.mp mem
    change opt = some x at eq
    subst opt
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨y,_,atY,_,_,live,_⟩ := stock.read j (required j x get)
    cases get.symm.trans atY
    exact live
  | @pair _ m n _ _ _ _ _ _ fs =>
    cases shape
    exact ⟨.pack () m n,rfl,trivial,(field_modes fs).1⟩
  | @node k _ j row _ _ _ _ fs =>
    cases shape
    exact ⟨.intro k j ((row.fields.map (Field.binding k)).map Binder.mode),rfl,
      ⟨rfl,rfl,(field_modes fs).2⟩,(field_modes fs).1⟩

-- The row can be reconstructed from the retained operands, without
-- inspecting their values, even with a nonempty continuation.
theorem reassemble {i : Machine.Inputs} {fs : List Slot}
    (h : fs.map Slot.mode = (Machine.modes i).filter Grant.live)
    (a : Pop.Store) (bs : Blocks) (ops : List Op) (rest : List Slot) :
    Machine.step Pop.sparse bs ⟨a,fs ++ rest,Machine.instruction i :: ops⟩ =
      some ⟨Pop.push a (Machine.kind i,fs),⟨linear,.ptr a.next⟩::rest,ops⟩ := by
  have live : ∀ x ∈ fs, x.mode.live = true := by
    intro x mem
    have hit := List.mem_map_of_mem (f := Slot.mode) mem
    rw [h] at hit
    exact (List.mem_filter.mp hit).2
  have len : fs.length = ((Machine.modes i).filter Grant.live).length := by rw [← h,List.length_map]
  rw [Machine.build_step Pop.sparse bs a ops rest i len]
  unfold Machine.fields
  rw [← h,(paintSame fs live).2]
  rfl

-- Every row in the logical history, including those later retired.
def Origins (b : Book) (a : History) (share : Nat → Prop) (f : Nat → List Nat) :=
  ∀ j k fs, a[j]? = some (k,fs) →
    ∃ i : Machine.Inputs, ∃ sn : SN (b.terms j),
      Machine.kind i = k ∧ fs.map Slot.mode = (Machine.modes i).filter Grant.live ∧
      FitsIntro i (b.terms j) ∧ FitsIntro i (Total.nf (b.terms j) sn) ∧
      (∀ n y, Kernel.compute n (b.terms j) = .ok y → FitsIntro i y) ∧
      f j = Flow.token share j ++ Flow.held f fs

theorem origins {d : Surface.Kernel} {p b a f}
    (ok : SoundBook d.fams.sig b)
    (rec : Records (shareAt d.fams.sig b.ty) p b.objs a)
    (law : Flow.Law (shareAt d.fams.sig b.ty) a f) :
    Origins b a (shareAt d.fams.sig b.ty) f := by
  intro j k fs hit
  obtain ⟨o,loc,shape,rfl,_⟩ := rec j k fs hit
  obtain ⟨src,typed⟩ := ok j o loc
  obtain ⟨i,ki,form,layout⟩ := from_source src shape
  have sn := d.log.tabled.table.2.ready.strong .nil typed
  refine ⟨i,sn,ki,layout,form,?_,?_,law.unfoldAt _ _ _ hit⟩
  · rw [Total.nf_eq]
    obtain ⟨n,h⟩ := M1.Total.computed sn
    exact fits_star form (Compute.correct h).1
  · intro n y h
    rw [Kernel.compute_eq] at h
    exact fits_star form (Compute.correct h).1

theorem checked {d x ty out} (hit : Fused.compile d x ty = some out) :
    ∃ u tree a v b f w nf,
      Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) tree u ∧
      tree.lower.program = out.program ∧ SoundBook d.fams.sig b ∧
      Points b v w ∧ Star (Generate.Entry d x) w ∧ Star w nf ∧
      (∃ k, Kernel.compute k (Generate.Entry d x) = .ok nf) ∧
      Represents d.fams.sig out.program (Arena.image (finish a v).arena) v w ∧
      Records (shareAt d.fams.sig b.ty) out.program b.objs a ∧
      Path (shareAt d.fams.sig b.ty) out.program.blocks (start out.program)
        ⟨a,[⟨linear,v⟩],[]⟩ ∧
      Conserve.Conserved out.program a (shareAt d.fams.sig b.ty) f ∧
      Origins b a (shareAt d.fams.sig b.ty) f := by
  obtain ⟨u,tree,sp,paid,eq,entry⟩ := Fused.preparedProgram hit
  obtain ⟨a,v,w,nf,_,_,_,rep,red,last,⟨k,done⟩,_,b,book,pt,_,rec,path⟩ := Arena.detailed entry
  obtain ⟨f,law⟩ := Conserve.path rec path
  refine ⟨u,tree,a,v,b,f,w,nf,sp,paid,eq,book,pt,red,last,⟨k,?_⟩,?_,?_,?_,?_,origins (d := d) book rec law.1⟩
  · rw [Kernel.compute_eq]; exact done k (Nat.le_refl _)
  · rw [← eq]; exact rep
  · rw [← eq]; exact rec
  · rw [← eq]; exact path
  · rw [← eq]; exact law

open Arena.Pop Arena.Flow

-- Tie exactly this history to the actual sparse result at any successful bound.
theorem realizes {sig p b a f v s z n} (book : SoundBook sig b)
    (rec : Records (shareAt sig b.ty) p b.objs a)
    (path : Path (shareAt sig b.ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩)
    (law : Law (shareAt sig b.ty) a f)
    (hit : Machine.run (Live.retire sig) p n = some (s,z)) :
    z = v ∧ Live.Sound ⟨a,[⟨linear,v⟩],[]⟩ s := by
  let init : Store := ⟨0,[]⟩
  have cov : Live.Sound (start p) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Live.Holds,start,vals]⟩
  have valid : Arena.Valid (start p) := by simp [Arena.Valid,start,Ordered,Arena.Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  have permit : Live.PermittedCut (Live.retire sig) p.blocks (shareAt sig b.ty) f a :=
    fun r pre post => Live.permitted book.typed rec law r pre post
  obtain ⟨k,t,sound,_,done⟩ := Live.completeUsing (past := []) permit law path
    (by simp [SlotsOK,start]) (by simp [Balance,issued,held,vals,start]) valid cov own rfl
  unfold Machine.run at hit
  have stable := Pop.stable hit k
  have eq := done (n+k) (by omega)
  simp only [Pop.frame,init,start] at eq
  unfold evaluateWith at stable
  rw [eq] at stable
  change some (reclaim t [⟨linear,v⟩],v) = some (s,z) at stable
  cases stable
  exact ⟨rfl,Live.reclaimSafe sound (invariant path.trace valid)⟩

-- One successful execution: same book, usage proof, logical allocation
-- history and actual store. Only visible rows must still be present.
theorem evaluated {d x ty n s v} (hit : Machine.execute d x ty n = some (s,v)) :
    Conserve.Scoped s v ∧ ∃ out w, ∃ (sn : SN (Generate.Entry d x)), ∃ u tree a, ∃ (b : Book), ∃ f,
      Fused.compile d x ty = some out ∧
      Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) tree u ∧
      tree.lower.program = out.program ∧
      Star (Generate.Entry d x) w ∧ Star w (Total.nf (Generate.Entry d x) sn) ∧
      SoundBook d.fams.sig b ∧ Points b v w ∧
      Records (shareAt d.fams.sig b.ty) out.program b.objs a ∧
      Live.ResultOf d.fams.sig out.program s v w ∧
      Live.Sound ⟨a,[⟨linear,v⟩],[]⟩ s ∧
      Conserve.Conserved out.program a (shareAt d.fams.sig b.ty) f ∧
      Origins b a (shareAt d.fams.sig b.ty) f := by
  obtain ⟨sc,out,_,sn,gen,_,_,_,agree⟩ := meet hit
  obtain ⟨u,tree,a,z,b,f,w,nf,sp,paid,code,book,pt,red,last,⟨k,h⟩,rep,rec,path,law,orig⟩ := checked gen
  unfold Machine.execute Fused.execute Fused.evaluate at hit
  rw [gen] at hit
  obtain ⟨rfl,sound⟩ := realizes book rec path law.1 (n := n) (z := v) (s := s) hit
  rw [agree k nf h] at last
  exact ⟨sc,out,w,sn,u,tree,a,b,f,gen,sp,paid,code,red,last,book,pt,rec,
    ⟨a,sound,rep⟩,sound,law,orig⟩

#print axioms paid_width
#print axioms Kernel.node_beta
#print axioms Machine.view_make
#print axioms Machine.build_use
#print axioms reassemble
#print axioms checked
#print axioms evaluated
end CommonStep
