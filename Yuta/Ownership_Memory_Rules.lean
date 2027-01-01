import Yuta.Ownership_Memory_Ledger

/-! Stack effects over immutable shapes. No rule refers to a physical
heap, a counter, a successful machine step or an allocation's lifetime. -/
namespace Yuta.Memory.Model

structure Config where
  history : History
  stack : List Slot
  code : List Op

inductive Build : Op → Kind → List YutaUsage.Grant → Prop where
  | closure : Build (.closure m idx ms) (.fn m idx) ms
  | pack : Build (.pack b c) .pair [b,c]
  | intro : Build (.intro k j ms) (.node k j) ms

def paint (ms : List YutaUsage.Grant) (xs : List Slot) :=
  ms.zipWith (fun m x => Slot.mk m x.val) xs

inductive Use (bs : List (List Op)) : Op → Kind → List Slot → List Slot →
    List Slot → List Op → Prop where
  | erased : m.live = false → bs[idx]? = some body →
      Use bs .app (.fn m idx) fs xs (fs ++ xs) body
  | call : m.live = true → bs[idx]? = some body →
      Use bs .app (.fn m idx) fs (⟨linear,v⟩::xs) (⟨m,v⟩::(fs ++ xs)) body
  | pair : fs.length = ([l,r].filter YutaUsage.Grant.live).length →
      Use bs (.split l r) .pair fs xs (fs ++ xs) []
  | node : arms[j]? = some (idx,fs.length) → bs[idx]? = some body →
      Use bs (.elim k arms) (.node k j) fs xs (fs ++ xs) body

-- The prefix before a selected slot is the stack of temporary operands.
inductive Rule (bs : List (List Op)) : Config → Config → Prop where
  | unit : Rule bs ⟨a,xs,.unit::ops⟩ ⟨a,⟨linear,.unit⟩::xs,ops⟩
  | swap : Rule bs ⟨a,x::y::xs,.swap::ops⟩ ⟨a,y::x::xs,ops⟩
  | move : m.runtime = .once → Rule bs ⟨a,pre ++ ⟨m,v⟩::xs,.load pre.length::ops⟩
      ⟨a,⟨linear,v⟩::(pre ++ ⟨.index,tomb v⟩::xs),ops⟩
  | copy : Rule bs ⟨a,pre ++ ⟨reuse,v⟩::xs,.load pre.length::ops⟩
      ⟨a,⟨linear,v⟩::(pre ++ ⟨reuse,v⟩::xs),ops⟩
  | drop : m = reuse ∨ m = .index →
      Rule bs ⟨a,pre ++ ⟨m,v⟩::xs,.drop pre.length::ops⟩ ⟨a,pre ++ xs,ops⟩
  | bind : m.live = true →
      Rule bs ⟨a,⟨linear,v⟩::xs,.bind m::ops⟩ ⟨a,⟨m,v⟩::xs,ops⟩
  | new : Build op k ms → args.length = (ms.filter YutaUsage.Grant.live).length →
      (∀ x ∈ args, x.mode.live = true) →
      Rule bs ⟨a,args ++ xs,op::ops⟩
        ⟨a ++ [(k,paint (ms.filter YutaUsage.Grant.live) args)],⟨linear,.ptr a.length⟩::xs,ops⟩
  | openBox : a[i]? = some (k,fs) → Use bs op k fs xs ys body →
      Rule bs ⟨a,⟨linear,.ptr i⟩::xs,op::ops⟩ ⟨a,ys,body ++ ops⟩

-- Prefixes are allowed to end anywhere. No termination assumption is needed.
inductive Plan (bs : List (List Op)) : Nat → Config → Prop where
  | zero : Plan bs 0 c
  | done : Plan bs n ⟨a,[⟨linear,v⟩],[]⟩
  | next : Rule bs c d → Plan bs n d → Plan bs (n+1) c

def Scheduled (p : Program) := ∀ n, Plan p.blocks n ⟨[],[],p.entry⟩

theorem Plan.short {bs n c} (p : Plan bs (n+1) c) : Plan bs n c := by
  induction n generalizing c with
  | zero => exact .zero
  | succ n ih =>
    cases p with
    | done => exact .done
    | next r q => exact .next r (ih q)

def frame (bs : List (List Op)) (c : Config) (h : Heap) (pending : List Value := []) : Frame :=
  ⟨bs,c.code,c.stack,h,pending⟩

def Realizes (bs : List (List Op)) (c : Config) (s : Frame) :=
  s.blocks = bs ∧ s.code = c.code ∧ s.stack = c.stack ∧
    Ledger c.history s.heap (s.pending ++ vals c.stack)

variable {bs : List (List Op)} {h : Heap} {a : History} {ops : List Op}
  {xs ys fs : List Slot} {v : Value} {op : Op} {k : Kind} {ms : List YutaUsage.Grant}

theorem paint_vals (len : xs.length = ms.length) :
    vals (paint ms xs) = vals xs := by
  induction ms generalizing xs with
  | nil => simp at len; simp [len,paint,vals]
  | cons m ms ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp at len
      exact congrArg (List.cons x.val) (ih len)

theorem paint_append (len : xs.length = ms.length) :
    paint ms (xs ++ ys) = paint ms xs := by
  induction ms generalizing xs with
  | nil => simp [paint]
  | cons m ms ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp at len
      exact congrArg (List.cons (Slot.mk m x.val)) (ih len)

theorem Build.run (b : Build op k ms) (len : xs.length = (ms.filter YutaUsage.Grant.live).length)
    (l : Ledger a h (vals (xs ++ ys))) :
    ∃ s, execute ⟨bs,ops,xs ++ ys,h,[]⟩ op = .ok s ∧
      Realizes bs ⟨a ++ [(k,paint (ms.filter YutaUsage.Grant.live) xs)],⟨linear,.ptr a.length⟩::ys,ops⟩ s := by
  have q : Ledger a h (vals (paint (ms.filter YutaUsage.Grant.live) xs) ++ vals ys) := by
    rw [paint_vals len]; simpa [vals] using l
  have eq : execute ⟨bs,ops,xs ++ ys,h,[]⟩ op = alloc ⟨bs,ops,xs ++ ys,h,[]⟩ k ms := by
    cases b <;> rfl
  rw [eq]
  have z := paint_append (ys := ys) len
  unfold paint at z
  have d : (xs ++ ys).drop (ms.filter YutaUsage.Grant.live).length = ys := by rw [← len]; simp
  have le : ¬ (xs ++ ys).length < (ms.filter YutaUsage.Grant.live).length := by simp [len]
  simp only [alloc,le,↓reduceIte,z,d,pure,Except.pure]
  refine ⟨_,rfl,rfl,rfl,?_,?_⟩
  · simp [l.size]
  · simpa only [l.size,paint,vals,List.nil_append,List.map_cons] using q.add k

theorem Use.run {i body} (u : Use bs op k fs xs ys body)
    (l : Ledger a h (.ptr i :: vals xs)) (m : a[i]? = some (k,fs)) :
    ∃ s, execute ⟨bs,ops,⟨linear,.ptr i⟩::xs,h,[]⟩ op = .ok s ∧
      Realizes bs ⟨a,ys,body ++ ops⟩ s := by
  obtain ⟨⟨k',fs',refs⟩,e⟩ := l.live (List.mem_cons_self ..)
  have z := (l.matchBox _ _ e).1
  rw [m] at z
  cases z
  obtain ⟨t,p,q⟩ := l.openBox e
  have r : Ledger a t (vals ys) := by
    apply q.change
    intro j
    cases u <;> simp [vals,List.count_cons] <;> omega
  refine ⟨⟨bs,body ++ ops,ys,t,[]⟩,?_,rfl,rfl,rfl,r⟩
  cases u with
  | erased live found | call live found =>
    simp [execute,executeWith,p,bind,Except.bind,live,enter,found,pure,Except.pure]
  | pair len => simp [execute,executeWith,p,bind,Except.bind,len,pure,Except.pure]
  | node tag found => simp [execute,executeWith,p,bind,Except.bind,tag,enter,found,pure,Except.pure]



theorem removeAt (pre : List Slot) (x : Slot) :
    (pre ++ x::xs).eraseIdx pre.length = pre ++ xs := by
  induction pre <;> simp_all

theorem Rule.run {c d} (rule : Rule bs c d) (l : Ledger c.history h (vals c.stack)) :
    ∃ s, step (.active (frame bs c h)) = .active s ∧ Realizes bs d s := by
  suffices ∃ s, execute ⟨bs,c.code.tail,c.stack,h,[]⟩ (c.code.headD .unit) = .ok s ∧
      Realizes bs d s by
    obtain ⟨s,p,q⟩ := this
    refine ⟨s,?_,q⟩
    cases rule <;> simp only [List.tail_cons,List.headD_cons] at p <;>
      simp [step,advance,advanceWith,frame,p,pure,Except.pure] <;> rfl
  cases rule with
  | new b len _ => exact b.run len l
  | openBox m u => exact u.run l m
  | unit =>
    refine ⟨_,rfl,rfl,rfl,rfl,l.change ?_⟩
    simp [vals]
  | swap =>
    refine ⟨_,rfl,rfl,rfl,rfl,l.change ?_⟩
    intro i; simp [vals,List.count_cons]; omega
  | bind live =>
    simp only [List.tail_cons,List.headD_cons,execute,executeWith,live,Bool.not_true, Bool.false_eq_true,
      ↓reduceIte,pure,Except.pure]
    exact ⟨_,rfl,rfl,rfl,rfl,l⟩
  | @move a pre xs ops v m once =>
    have ne : m ≠ reuse := by rintro rfl; revert once; decide
    refine ⟨⟨bs,ops,⟨linear,v⟩::(pre ++ ⟨.index,tomb v⟩::xs),h,[]⟩,?_,rfl,rfl,rfl,l.change ?_⟩
    · simp [execute,executeWith,ne,once,pure,Except.pure]
    · intro i; cases v <;> simp [vals,tomb,List.count_cons] <;> omega
  | @copy a pre xs ops v =>
    obtain ⟨t,p,q,_⟩ := l.copy (v := v) (by simp [vals])
    refine ⟨⟨bs,ops,⟨linear,v⟩::(pre ++ ⟨reuse,v⟩::xs),t,[]⟩,?_,rfl,rfl,rfl,q⟩
    simp [execute,executeWith,p,pure,Except.pure]; rfl
  | @drop m a pre xs ops v ok =>
    refine ⟨⟨bs,ops,pre ++ xs,h,[v]⟩,?_,rfl,rfl,rfl,l.change ?_⟩
    · rcases ok with rfl|rfl <;> simp [execute,executeWith,removeAt,pure,Except.pure]
    · intro i; simp [vals,List.count_cons]; omega

end Yuta.Memory.Model
