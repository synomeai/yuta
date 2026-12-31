import Yuta.Surface.Observation
import research.Memory.Main

/-! A common observation and a calling convention for the erased machine. -/
namespace Common
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Memory
open Surface.Machine

-- The pure evaluator shares definitions. The heap machine expands them.
-- Their fuel and allocation histories need not agree.
def MatchResult {D : Fams} (T : Table D) (m : Yuta.Admission.Module D) (t : Expr) (p : Program) :=
  ∃ v h x w nf,
    (∃ k, ∀ n ≥ k, loadAt T.ready n m t = .ok v) ∧
    (∃ n, Yuta.Memory.run n (init p) = .done h x) ∧
    Represents D.sig p h x w ∧ Star w nf ∧
    (∀ n u, computeAt n ((scope m.items).at_ t) = .ok u → u = nf) ∧
    (∀ l b, viewAt (families D.sig) l v = .ok b ↔ Yuta.Observation.payload (families D.sig) l nf = .ok b) ∧
    (∀ d, Yuta.Memory.View D.sig w d → Yuta.Memory.Reads h x d)

theorem common {D : Fams} {t a u} (tab : Tabled D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) (ok : TermOK D (scope m.items) t a u) :
    AllResults D.sig ((scope m.items).at_ t) (fun p =>
      Guarantees D.sig ((scope m.items).at_ t) p ∧ MatchResult tab.table.2 m t p) := by
  obtain ⟨v,z,load,_,_,answer,showV⟩ := Surface.Machine.runs tab.table.2 m whole ok
  apply (guarantees tab m.built whole ok).map
  intro p g
  obtain ⟨n,h,x,w,nf,done,rep,_,toNF,k,comp⟩ := g.2.2.1
  have eq := answer k nf (comp k (Nat.le_refl _))
  subst nf
  exact ⟨g,v,h,x,w,z,load,⟨n,done⟩,rep,toNF,answer,showV,fun _ => rep.read⟩

end Common

namespace Yuta.Memory.Threaded

-- A suspended block is a pointer to an immutable suffix. No copying on call.
def resume (s : Frame) (k : List Op) : Frame := { s with code := s.code ++ k }

theorem tailCall (s : Frame) (op : Op) (k : List Op) :
    execute (resume s k) op = (execute s op).map (fun t => resume t k) := by
  cases s
  cases op <;>
    simp only [execute,executeWith,resume,alloc,enter,bind,Except.bind,pure,Except.pure,Except.map] <;>
    repeat' first | rfl | contradiction | simp_all only [↓reduceIte, List.append_assoc] | split

-- A cursor is the head instruction and the remaining part of its block.
-- In particular an empty return address is never pushed.
abbrev PCs := List (Op × List Op)

def push : List Op → PCs → PCs
  | [], k => k
  | o::os, k => (o,os)::k

def flatten : PCs → List Op
  | [] => []
  | (o,os)::k => o :: (os ++ flatten k)

@[simp] theorem pushed (os k) : flatten (push os k) = os ++ flatten k := by
  cases os <;> rfl

inductive Target where
  | live (blocks : List (List Op)) (pc : PCs) (stack : List Slot) (heap : Heap) (pending : List Value)
  | done (h : Heap) (v : Value)
  | fault (e : Fault)

def decode : Target → State
  | .live bs pc xs h ps => .active ⟨bs,flatten pc,xs,h,ps⟩
  | .done h v => .done h v
  | .fault e => .failed e

def attach (k : PCs) : State → Target
  | .active s => .live s.blocks (push s.code k) s.stack s.heap s.pending
  | .done h v => .done h v
  | .failed e => .fault e

-- Run the existing primitive with no caller code. A callee, if any, is
-- returned in t.code. Only the proof uses flatten.
def tick : Target → Target
  | .live bs ((o,os)::k) xs h [] =>
    match execute ⟨bs,[],xs,h,[]⟩ o with
    | .ok t => attach (push os k) (.active t)
    | .error e => .fault e
  | .live bs pc xs h ps => attach pc (step (.active ⟨bs,[],xs,h,ps⟩))
  | t => t

theorem tick_eq (t : Target) : decode (tick t) = step (decode t) := by
  cases t with
  | done | fault => rfl
  | live bs pc xs h ps =>
    cases ps with
    | nil =>
      cases pc with
      | nil =>
        cases xs with
        | nil => rfl
        | cons x xs => cases xs <;> rfl
      | cons pair k =>
        obtain ⟨o,os⟩ := pair
        let s : Frame := ⟨bs,[],xs,h,[]⟩
        have eq := tailCall s o (os ++ flatten k)
        simp only [s,resume,List.nil_append] at eq
        simp only [tick,decode,flatten,step,advance,advanceWith,eq,bind,Except.bind,
          pure,Except.pure,Except.map]
        cases execute ⟨bs,[],xs,h,[]⟩ o <;> simp [attach]
    | cons x ps =>
      cases x with
      | unit | moved => simp [tick,step,advance,advanceWith,attach,decode,push,pure,Except.pure]
      | ptr i =>
        cases rel : release h i with
        | error => simp [tick,step,advance,advanceWith,rel,bind,Except.bind,attach,decode]
        | ok pair =>
          obtain ⟨h',last⟩ := pair
          cases last <;> cases e : read h i <;>
            simp [tick,step,advance,advanceWith,rel,e,bind,Except.bind,pure,Except.pure,attach,decode,push]

def loop : Nat → Target → Target
  | 0,t => t
  | n+1,t => loop n (tick t)

theorem loop_eq (n t) : decode (loop n t) = run n (decode t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [loop,ih,tick_eq,run]

def start (p : Program) := attach [] (init p)

theorem exactRun (n p) : decode (loop n (start p)) = run n (init p) := by
  rw [loop_eq]
  simp [start,attach,init,decode,flatten]

end Yuta.Memory.Threaded

namespace Common
open Yuta.Term Yuta.Metatheory Yuta.Memory Yuta.Memory.Model Surface.Machine Yuta.Observation
open Yuta.Admission
def dataOf : Yuta.Observation.View → Yuta.Memory.Data
  | .node k j xs => .node k j (xs.map dataOf)
  | .pair xs => .pair (xs.map dataOf)

variable {D : Fams} {p : Program} {h : Heap} {terms : Names}

def Projects (D : Fams) (h : Heap) (terms : Names) (l : Nat) :=
  ∀ {v t u b}, Says terms v t → (∀ i, v = .ptr i → ∃ box, cell h i = some box) →
    Star t u → payload (families D.sig) l u = .ok b → Yuta.Memory.View D.sig t (dataOf b)

theorem fields {l ms fs xs} (ih : Projects D h terms l)
    (live : ∀ i, Yuta.Memory.Value.ptr i ∈ edges h → ∃ box, cell h i = some box)
    (c : Contents terms ms fs xs) (sub : ∀ v ∈ vals fs, v ∈ edges h)
    {ys out} (len : ys.length = xs.length)
    (parts : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → Star x y)
    (ok : (retained (ms.zip ys)).mapM (payload (families D.sig) l) = .ok out) :
    ViewArgs D.sig ms xs (out.map dataOf) := by
  induction c generalizing ys out with
  | nil =>
    cases List.length_eq_zero_iff.mp len
    cases ok
    exact .nil
  | skip off _ rec =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      apply ViewArgs.skip off
      simp [retained,visible,off] at ok
      exact rec sub (Nat.succ.inj len) (fun i => parts (i+1)) ok
  | keep on say _ rec =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.zip_cons_cons, retained,List.flatMap_cons,visible,on,ite_true,
        List.singleton_append,List.mapM_cons,bindOK,pureOK] at ok
      obtain ⟨b,hb,bs,rest,rfl⟩ := ok
      exact .keep on (ih say (fun i e => live i (sub _ (by rw [← e]; exact .head _)))
        (parts 0 _ y rfl rfl) hb)
        (rec (fun v m => sub v (.tail _ m)) (Nat.succ.inj len) (fun i => parts (i+1)) rest)

theorem projects {ty} (typed : HeapTyped D.sig p h terms ty)
    (live : ∀ i, Yuta.Memory.Value.ptr i ∈ edges h → ∃ box, cell h i = some box)
    (l) : Projects D h terms l := by
  obtain ⟨world,tw,link⟩ := typed
  induction l with
  | zero => exact fun _ _ _ e => nomatch e
  | succ l ih =>
    intro v t u b say root path ok
    cases say with
    | @address i =>
      obtain ⟨box,e⟩ := root i rfl
      obtain ⟨o,m,_,f⟩ := link i box e
      have sub : ∀ v ∈ vals o.slots, v ∈ edges h := by rw [← f]; exact fun _ => fieldEdge e
      generalize ht : terms i = t at path ⊢
      have desc := (tw _ _ m).1
      rw [ht] at desc
      cases desc with
      | fn =>
        obtain ⟨_,_,rfl⟩ := lamHead path
        exact False.elim (noView (.inr ⟨_,_,_,_,rfl⟩) ok)
      | pair join c =>
        obtain ⟨s,x,y,rfl,ps,px,py⟩ := packParts path
        cases s <;> try contradiction
        obtain ⟨rfl,rfl,_⟩ := (join.symm.trans ps.join).sigma
        simp only [Yuta.Observation.payload,bindOK,pureOK] at ok
        obtain ⟨out,q,rfl⟩ := ok
        rw [dataOf]
        apply Yuta.Memory.View.pair join
        apply fields ih live c sub (ys := [x,y]) rfl _ (out := out)
        · simpa [retained] using q
        · rintro (_|(_|i)) a b ha hb <;> simp at ha hb <;> subst a b
          · exact px
          · exact py
      | node key row c =>
        obtain ⟨ys,rfl,len,parts⟩ := introParts path
        simp only [Yuta.Observation.payload,bindOK,findFamily key,Except.ok.injEq,exists_eq_left',row] at ok
        split at ok <;> simp only [bindOK,pureOK] at ok
        obtain ⟨out,q,rfl⟩ := ok
        rw [dataOf]
        exact .node key row (fields ih live c sub len parts (by rw [List.map_map,List.zip_map_left]; exact q))
        · obtain ⟨_,bad,_⟩ := ok; contradiction
    | _ => exact False.elim (noView (.inl (formerStar path rfl)) ok)
end Common
open Yuta.Memory
namespace Common
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine Yuta.Memory.Threaded

-- The path used by Link on complete modules.
theorem displayed (d : Surface.Kernel) {t ty v b}
    (ok : d.accepts t ty = true) (whole : Whole d.module.items)
    (loaded : d.load t = .ok v)
    (shown : view d.families v = .ok b) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t)) (fun p =>
      Guarantees d.fams.sig ((scope d.module.items).at_ (d.entry t)) p ∧
      ∃ n h x, loop n (start p) = .done h x ∧ Yuta.Memory.Reads h x (dataOf b)) := by
  obtain ⟨_,yes⟩ := d.acceptedTerm ok
  rw [d.module.eq] at yes
  apply (common d.log.tabled d.module whole yes).map
  rintro p ⟨g,y,h,x,w,nf,⟨k,hk⟩,⟨n,done⟩,rep,path,_,views,read⟩
  have eq := Agree.load d.log.tabled.table.2 d.module
    (d.entry t) k limit y v (hk k (Nat.le_refl _)) loaded
  subst v
  refine ⟨g,n,h,x,?_,read _ ?_⟩
  · rw [← exactRun] at done
    cases e : loop n (start p) <;> rw [e] at done <;> cases done <;> rfl
  · obtain ⟨terms,ty,typed,says,live⟩ := rep
    exact projects (D := d.fams) typed (fun i m => live i (.tail _ m)) limit says
      (fun i e => live i (by simp [e])) path ((views limit b).mp shown)

-- Every derivation of the direct erasure factors through the existing tree.
theorem factor {d g t e} : Erase d g t e ↔ ∃ r, TreeAt d g t r ∧ r.lower = e := by
  refine ⟨fun er => ?_,by rintro ⟨_,h,rfl⟩; exact h.lower⟩
  induction er using Erase.rec
    (motive_2 := fun g ms xs es _ => ∃ r, ArgsOf d g ms xs r ∧ r.lower = es)
    (motive_3 := fun g k cs es _ => ∃ r, MethodsOf d g k cs r ∧ r.lower = es) with
  | var => exact ⟨_,.var,rfl⟩
  | univ => exact ⟨_,.univ,rfl⟩
  | fam => exact ⟨_,.fam,rfl⟩
  | pi => exact ⟨_,.pi,rfl⟩
  | sigma => exact ⟨_,.sigma,rfl⟩
  | lam _ ih => obtain ⟨_,h,rfl⟩ := ih; exact ⟨_,.lam h,rfl⟩
  | app j v _ _ f x => obtain ⟨_,a,rfl⟩ := f; obtain ⟨_,b,rfl⟩ := x; exact ⟨_,.app j v a b,rfl⟩
  | split j v _ _ x t => obtain ⟨_,a,rfl⟩ := x; obtain ⟨_,b,rfl⟩ := t; exact ⟨_,.split j v a b,rfl⟩
  | pack v _ xs => obtain ⟨_,a,rfl⟩ := xs; exact ⟨_,.pack v a,rfl⟩
  | intro k j _ xs => obtain ⟨_,a,rfl⟩ := xs; exact ⟨_,.intro k j a,rfl⟩
  | elim k p b _ _ x a => obtain ⟨_,q,rfl⟩ := x; obtain ⟨_,r,rfl⟩ := a; exact ⟨_,.elim k p b q r,rfl⟩
  | nil => exact ⟨_,.nil,rfl⟩
  | skip m _ ih => obtain ⟨_,q,rfl⟩ := ih; exact ⟨_,.skip m q,rfl⟩
  | keep m _ _ x xs => obtain ⟨_,a,rfl⟩ := x; obtain ⟨_,b,rfl⟩ := xs; exact ⟨_,.keep m a b,rfl⟩
  | empty => exact ⟨_,.empty,rfl⟩
  | cons _ _ x xs => obtain ⟨_,a,rfl⟩ := x; obtain ⟨_,b,rfl⟩ := xs; exact ⟨_,.cons a b,rfl⟩

theorem budget {d g t e u} (closed : d.slots = []) (sig : Yuta.Typing.Tidy d.sig)
    (spent : Yuta.Typing.Spends d g t u) (er : Erase d g t e) : Mask u e.uses := by
  obtain ⟨r,paid⟩ := erasePaid closed spent
  have eq := er.unique sig (fun _ b h => ⟨b,h,.refl _⟩) paid.tree.lower
  rw [eq,Tree.use]
  exact paid.tracks
end Common
#print axioms Common.displayed
#print axioms Common.factor
#print axioms Common.budget
#print axioms Yuta.Memory.Threaded.exactRun

namespace Common
open Yuta.Term Yuta.Memory

-- A raw expression, not a claim about acceptance. The outer name occurs
-- only in the parameter type. Name dependency and runtime capture differ.
theorem differentDemand (d : Yuta.Typing.Column) (g : Ctx) :
    let t := Expr.lam .once linear (.var 0) (.univ 0)
    Surface.Machine.Reads t 0 ∧ ∃ r, TreeAt d g t r ∧ r.lower.uses 0 = false := by
  exact ⟨rfl,_,.lam .univ,rfl⟩

-- Keep the actual output of the existing code generator.
theorem treeProgram {s t p} : Compiles s t p ↔
    ∃ r, TreeOf s t r ∧ p = r.lower.program := by
  constructor
  · rintro ⟨e,h,rfl⟩
    obtain ⟨r,atR,rfl⟩ := factor.mp h
    exact ⟨r,atR,rfl⟩
  · rintro ⟨r,h,rfl⟩
    exact ⟨_,TreeAt.lower h,rfl⟩
end Common
#print axioms Common.differentDemand
#print axioms Common.treeProgram

namespace Common
def viewOf : Yuta.Memory.Data → Yuta.Observation.View
  | .node k j xs => .node k j (xs.map viewOf)
  | .pair xs => .pair (xs.map viewOf)

@[simp] theorem data_view (x : Yuta.Memory.Data) : dataOf (viewOf x) = x := by
  induction x using Yuta.Memory.Data.rec
    (motive_2 := fun xs => (xs.map viewOf).map dataOf = xs) with
  | _ => simp only [viewOf,dataOf,List.map_nil,List.map_cons, *]

@[simp] theorem view_data (x : Yuta.Observation.View) : viewOf (dataOf x) = x := by
  induction x using Yuta.Observation.View.rec
    (motive_2 := fun xs => (xs.map dataOf).map viewOf = xs) with
  | _ => simp only [viewOf,dataOf,List.map_nil,List.map_cons, *]

theorem uniqueDisplay {h v a b}
    (l : Yuta.Memory.Reads h v (dataOf a)) (r : Yuta.Memory.Reads h v (dataOf b)) :
    a = b := by simpa using congrArg viewOf (l.unique r)
end Common
#print axioms Common.uniqueDisplay
#print axioms Common.data_view
