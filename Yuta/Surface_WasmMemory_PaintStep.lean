import Yuta.Surface_WasmMemory_Paint

open Yuta (Paired)
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t u : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s z : State} {Γ Δ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome} {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat}
  {L M : List Fact} {a : Marks} {v : Value} {k : IR.Kind} {d : Nat}

def Tracking (m : Image) (ns : Bank) (i : Nat) (a : Marks) (ks : List IR.Kind)
    (s : State) (l : List Task) :=
  ∃ Γ L, Borrow.Valid m.D s ns Γ ∧ Stored m.D ns s L ∧ TraceCode m i a ks Γ L l

theorem advance_trace {w : Workers} {p : UnpackTable} {rest}
    (tracking : Tracking m ns i a ks s l) (growth : Growth s.heap ns z.heap ns)
    (bounds : Bounds z) (one : Step (w.localContext p i) s l z rest) :
    Tracking m ns i a ks z rest := by
  obtain ⟨Γ,L,b,sto,rule⟩ := tracking
  cases one with
  | @set d e z l ok =>
    cases rule with
    | simple fresh away expr plain next =>
      have h := expr.simple (c := w.localContext p i) fresh b plain (.inr ⟨z,ok,growth.back⟩)
      rw [ok] at h
      obtain ⟨eq,post⟩ := h
      refine ⟨_,_,post,?_,next⟩
      exact sto.change away eq (fun _ ne => Workers.set_off ok ne)
    | @drop _ _ _ r _ key rows fresh ne src shape next =>
      have value : Painted m.D ns s.heap (.data key true) (eval s (.var r)) := sto _ src
      have peek := (value.2 s.heap ns ⟨rfl,fun _ a => a⟩ b.world (List.Subset.refl _)).2 b.world
      simp only [setExp,openTag,Path.next] at ok
      split at ok <;> try contradiction
      next t j read =>
        cases ok
        have base := b.change (t := {s with heap := t}) growth rfl rfl
        have val : Borrow.Typed m.D t.start ns .num (j,0) :=
          ⟨.num,by simpa [afterTag,Path.bind] using bounds d,by intros; contradiction⟩
        have bound := (base.bind fresh val).restrict (Δ := Γ) (by simp)
        refine ⟨_,_,⟨bound.world,bound.small,bounds,?_⟩,?_,next⟩
        · intro f m
          have hf := bound.regs f m
          cases f <;> exact hf
        · obtain ⟨tagval,payload⟩ := tag_words b.world.good read
          intro f mem
          cases List.mem_singleton.mp mem
          simp only [Record,afterTag,Path.bind,put_at,put_ne ne]
          intro a row eq hit idx k field shared
          rw [← eq,tagval] at hit
          have st : t.start = s.heap.start := growth.start
          rw [payload,st]
          exact peek key rows row rfl shape hit idx k field shared
    | @read _ _ _ r idx row k _ fresh away src hit shared next =>
      have field : SharedRow m.D ns s.heap (s.val r) row := sto _ src
      have graph := field idx k hit shared
      simp [setExp,Path.next] at ok
      split at ok <;> try contradiction
      next t y read =>
        cases ok
        have val : Borrow.Typed m.D s.heap.start ns k (y,s.heap.epoch y) := by
          rw [read_word read]
          exact ⟨graph,(s.heap.mem _).isLt,fun x mem eq _ =>
            (b.world.back.valid _ mem).gen.trans (congrArg s.heap.epoch eq)⟩
        exact ⟨_,_,b.bind fresh val,sto.change away rfl
          (fun _ ne => by simp [eval,Path.bind,put_ne ne]),next⟩
    | @make _ _ d n key name xs row _ fresh away head small size src next =>
      have ps := source_values b sto src
      have init : (eval s (.const n)).1 = n := Nat.mod_eq_of_lt small
      simp only [setExp,build,List.map_cons,init,Path.next] at ok
      split at ok <;> try contradiction
      next t q made =>
        cases ok
        have made' : make s.heap true (n::(xs.map (eval s)).map Prod.fst) (w.localContext p i).grow = .ok t q := by
          simpa [Function.comp_def] using made
        obtain ⟨ext,new⟩ := constructed b.world small (by simpa using size) head ps made' growth.start
        have base := b.change (t := {barrier s with heap := t}) growth rfl rfl
        have val : Borrow.Typed m.D t.start ns .num (q,t.epoch q) := ⟨.num,new.1,by intros; contradiction⟩
        refine ⟨_,_,(base.bind fresh val).restrict (by simp),?_,next⟩
        intro f mf
        rcases List.mem_cons.mp mf with rfl|mf
        · simpa [Record,eval,Path.bind] using new
        obtain ⟨mem,slot⟩ := List.mem_filter.mp mf
        cases f with
        | slot r k =>
          have prev : Painted m.D ns s.heap k (eval s (.var r)) := sto _ mem
          simpa only [Record,eval,Path.bind,barrier,put_ne (away _ mem : r ≠ d)] using prev.keep ext
        | _ => contradiction
  | direct ok => simp [call,Workers.localContext,UnpackTable.direct] at ok
  | indirect => cases rule
  | join =>
    cases rule with
    | join src keep bind next =>
      have e := deposit (b.restrict keep) (by simp [Stored]) bind (source_values b sto src)
      exact ⟨_,_,e.1,e.2,next⟩
  | choose hit =>
    cases rule with
    | choose pick live choices narrow arms =>
      refine ⟨_,_,(narrow _ (List.getElem?_eq_some_iff.mp hit).choose).enter b _,?_,arms _ _ _ hit⟩
      exact sto.enter (choices _ (List.getElem?_eq_some_iff.mp hit).choose) _
  | endCase hit =>
    cases rule with
    | branch pick live choices narrow arms =>
      refine ⟨_,_,(narrow _ (List.getElem?_eq_some_iff.mp hit).choose).enter b _,?_,arms _ _ hit⟩
      exact sto.enter (choices _ (List.getElem?_eq_some_iff.mp hit).choose) _

-- The original ledger stays available even when the worker has
-- temporarily moved part of it into the protected caller suffix.
structure Fixed (base : Bank) (h : Heap) (ns extra : Bank) : Prop where
  unique : (base.map Cell.ptr).Nodup
  protectedCells : ∀ x ∈ base, x.ptr < h.entry ∨ x.privateCell = false
  sub : base ⊆ ns ++ extra

variable {base extra ss : Bank} {w : Workers} {p : UnpackTable}

theorem Fixed.back (a : Fixed base h ns extra) (b : Backed h (ns ++ extra)) :
    Backed h base := ⟨a.unique,fun x m => b.valid x (a.sub m)⟩

theorem Fixed.flow (a : Fixed base h ns extra) (f : Flow h ns t bs) :
    Fixed base t bs extra := by
  refine ⟨a.unique,by rw [f.frame.entry]; exact a.protectedCells,?_⟩
  intro x m
  rcases List.mem_append.mp (a.sub m) with g|g
  · exact List.mem_append_left _ (f.old x g (a.protectedCells x m))
  · exact List.mem_append_right _ g

def Watching (m : Image) (base ss : Bank) (f : IR.Sig) : Workers.Point → Prop
  | .enter i h vs => m.D.signatures[i]? = some f ∧ Small m.D h.start ∧
      Paired (Meaning m.D base h) (modes m i f.args) vs ∧
      ∃ sig ns spent extra, m.w.Input i h vs sig ns spent extra ∧ ss ⊆ ns ∧ Fixed base h ns extra
  | .run i s l => m.D.signatures[i]? = some f ∧ Tracking m base i (modes m i f.args) f.result s l ∧
      ∃ sig b ns extra, m.w.Inside m.p i s l sig b ns extra ∧ ss ⊆ ns ∧ Fixed base s.heap ns extra

def ReferenceTable (m : Image) :=
  ∀ i f sig, m.D.signatures[i]? = some f → m.w.fns[i]?.join = some sig →
    sig.result = f.result.map IR.Kind.root ∧ References m i f.args f.result

theorem from_projection {gained} (closed : complete m.D m.keys = true)
    (check : ks.all (covered m.keys) = true)
    (vals : Tuple (layout m.w.defs) h.start ns ((ks.map IR.Kind.root).map erased) vs gained) :
    Paired (Meaning m.D base h) (loose ks) vs := by
  induction ks generalizing vs gained with
  | nil => cases vals; exact .nil
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp check
    cases vals with
    | cons head tail =>
      refine .cons (show Painted m.D base h k _ from ⟨head.bound,?_⟩) (ih rest tail)
      intro t bs _ _ _
      refine ⟨⟨complete_gap closed first,?_⟩,?_⟩
      case refine_2 =>
        rintro _ key rows row rfl shape atRow i kind atKind root
        have mem : key ∈ m.keys := by simpa [covered] using first
        have all := List.all_eq_true.mp closed _ mem
        rw [shape] at all
        have rowOk := List.all_eq_true.mp (show rows.all _ = true from all) _ (List.mem_of_getElem? atRow)
        exact (complete_gap closed (List.all_eq_true.mp rowOk _ (List.mem_of_getElem? atKind))).word root
      cases k with
      | data _ own => cases own <;> intros <;> contradiction
      | _ => intros; contradiction

theorem traced (table : m.w.CheckedFor m.env) (valid : m.p.Valid m.w.abi)
    (closed : complete m.D m.keys = true) (refs : ReferenceTable m)
    (pub : ∀ x ∈ ss, x.privateCell = false) (ev : Workers.Eval m.w m.p pt out)
    (reads : Workers.SharedArgs m.env ss ev) (pre : Watching m base ss f pt) :
    ∀ t ys, out = .ok (t,ys) → Paired (Meaning m.D base t) (loose f.result) ys := by
  induction ev generalizing f with
  | @enter j h vs out body ih =>
    obtain ⟨decl,small,vals,sig,ns,spent,extra,input,inc,fixed⟩ := pre
    obtain ⟨res,known⟩ := refs _ _ _ decl input.decl
    by_cases done : f.result.all (covered m.keys) = true
    · rintro t ys eq
      subst out
      have reply := Workers.sound_shared table valid (.enter body) pub reads sig ns spent extra input inc
      obtain ⟨_,_,_,_,tuple,_⟩ := Reply.witness reply
      rw [res] at tuple
      exact from_projection closed done tuple
    obtain ⟨Γ,L,bind,code⟩ := known done
    obtain ⟨b,bank,rest,inv,sub,perm,_⟩ := table.prepare (p := m.p) pub reads.1 input inc
    have init : Borrow.Valid m.D {heap := h} base [] :=
      ⟨⟨input.good,fixed.back input.backed⟩,small,fun _ => show 0 < modulus by decide,by simp [Models]⟩
    have b := deposit init (by simp [Stored]) bind vals
    refine ih reads.2 ⟨decl,⟨_,_,b.1,b.2,code⟩,_,_,_,_,inv,sub,?_⟩
    rw [Workers.start_heap]
    refine ⟨fixed.unique,fixed.protectedCells,?_⟩
    intro x m
    rw [← List.append_assoc]
    exact (perm.append_right extra).mem_iff.mpr (fixed.sub m)
  | step one _ ih =>
    obtain ⟨decl,tr,sig,b,ns,extra,inv,inc,fixed⟩ := pre
    obtain ⟨_,_,flow,next⟩ := Workers.Inside.step table valid inv one
    have after := fixed.flow flow
    have growth : Growth _ base _ base :=
      ⟨⟨flow.good,after.back next.backed⟩,flow.frame,flow.start,flow.sizes,List.Subset.refl _⟩
    exact ih reads ⟨decl,advance_trace tr growth next.assigned.2.1 one,_,_,_,_,next,
      flow.shared inc pub,after⟩
  | give last =>
    obtain ⟨_,⟨_,_,b,sto,rule⟩,_⟩ := pre
    cases last
    cases rule with
    | give src =>
      rintro _ _ e
      cases e; exact source_values b sto src
  | again last _ ih =>
    obtain ⟨decl,⟨_,_,b,sto,rule⟩,sig,_,ns,extra,inv,inc,fixed⟩ := pre
    obtain ⟨_,tuple,lin⟩ := Workers.Inside.close table inv last
    cases last
    cases rule with
    | again src =>
      exact ih reads ⟨decl,b.small,source_values b sto src,_,_,_,_,
        ⟨inv.decl,inv.safe.1,inv.sizes,inv.assigned.1,inv.backed,tuple,lin⟩,inc,fixed⟩
  | tail last direct _ ih =>
    obtain ⟨decl,⟨_,_,b,sto,rule⟩,sig,_,ns,extra,inv,inc,fixed⟩ := pre
    obtain ⟨_,callee,hit,_,_,tuple,lin⟩ := Workers.Inside.close table inv last
    cases last with
    | indirect => cases rule
    | tail =>
      cases rule with | tail target res src =>
      rw [← res]
      exact ih reads ⟨target,b.small,source_values b sto src,_,_,_,_,
        ⟨hit,inv.safe.1,inv.sizes,inv.assigned.1,inv.backed,tuple,lin⟩,inc,fixed⟩
  | @call j s ds id args l h ys out child rest ih cont =>
    obtain ⟨decl,⟨_,_,b,sto,rule⟩,sig,_,ns,extra,inv,inc,fixed⟩ := pre
    cases rule with
    | call target src dest next =>
      obtain ⟨constants,words,_,_,program,res⟩ := inv.assigned
      obtain ⟨callee,xs,_,hit,_,tuple,linear,_⟩ := site (extra := extra) program rfl
        constants words res inv.safe.1 (front inv.backed)
      have input : m.w.Input _ _ _ callee ns xs extra :=
        ⟨hit,inv.safe.1,inv.sizes,constants,inv.backed,tuple,linear⟩
      have vals := ih reads.1 ⟨target,b.small,source_values b sto src,_,_,_,_,input,inc,fixed⟩ h ys rfl
      obtain ⟨_,_,flow,after⟩ := inv.nested inc (Workers.sound_shared table valid child pub reads.1)
      have fixed' := fixed.flow flow
      have back := after.backed
      rw [resume_heap] at back
      have growth : Growth s.heap base h base :=
        ⟨⟨flow.good,fixed'.back back⟩,flow.frame,flow.start,flow.sizes,List.Subset.refl _⟩
      have post := deposit (b.change (t := {barrier s with heap := h}) growth rfl rfl)
        (by simp [Stored]) dest vals
      exact cont reads.2 ⟨decl,⟨_,_,post.1,post.2,next⟩,_,_,_,_,after,flow.shared inc pub,
        by rw [resume_heap]; exact fixed'⟩
  | stop | propagate | fuel => intros; contradiction

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
