import YutaRun.Dispatch

namespace YutaRun.Meaning
open YutaCore YutaUsage YutaCore.Case ModuleBoundary ModuleBoundary.Join YutaRun.Join
variable {t : Family.Table} {p q : Port t} {g d : List Value} {c : Code} {v : Value}

-- Direct semantics. The tag selects a single typed substitution. Each
-- live column is evaluated in the old frame, before the new frame is used.
def Forward (f : Switch p q) (j : Slot p.header) (g d : List Value) :=
  Frame (q.atSlot (f j).dest) d ∧
  ∀ i, if (modes (q.atSlot (f j).dest).ctx i).live then
    ∃ code, emit ((f j).send.plan i) = some code ∧ Runs g code (read d i.val)
  else read d i.val = .absent

def Direct : {p q : Port t} → Join.Path p q → (Slot q.header → Code) →
    Slot p.header → List Value → Value → Prop
  | _, _, .done _, last, j, g, v => Runs g (last j) v
  | _, _, .step f rest, last, j, g, v =>
    ∃ d, Forward f j g d ∧ Direct rest last (f j).dest d v

theorem collected {n} {F : Fin n → Type} {f : (i : Fin n) → E (F i)}
    {xs : (i : Fin n) → F i} (h : Case.collect f = .ok xs) (i : Fin n) :
    f i = .ok (xs i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Case.collect] at h
    cases a : f 0 <;> cases b : Case.collect (F := fun i => F i.succ) (fun i => f i.succ) <;>
      simp [a,b,bind,Except.bind,pure,Except.pure] at h
    subst xs
    cases i using Fin.cases with
    | zero => exact a
    | succ i => exact ih b i

theorem stage_ok (f : Switch p q) (h : stage f = .ok c) :
    ∃ args, (∀ j i, field f j i = .ok (args j i)) ∧ c = receiver p (stageBody f args) := by
  unfold stage at h
  cases e : Case.collect (F := fun j => Fin (q.atSlot (f j).dest).n → Code)
      (fun j => Case.collect (F := fun _ => Code) (field f j)) <;>
    simp [e,bind,Except.bind,pure,Except.pure] at h
  exact ⟨_,fun j i => collected (collected e j) i,h.symm⟩

def Matches (a : Interface) (g d : List Value) :=
  Frame a g ∧ Frame a d ∧ ∀ i : Fin a.n, Related (read g i.val) (read d i.val)

theorem Matches.extra {a : Interface} {plan : Plan a.n} (m : Matches a g d)
    (he : emit plan = some c) (tail : List Value) (h : Runs g c v) :
    ∃ w, Runs (d ++ tail) c w ∧ Related v w := by
  apply h.transfer
  intro i hi
  have lt := bounded he hi
  unfold read
  rw [List.getElem?_append_left (show i < d.length by rw [m.2.1.1]; exact lt)]
  exact m.2.2 ⟨i,lt⟩

theorem forward_sim {f : Switch p q} {j : Slot p.header} {out : List Value}
    (m : Matches (p.atSlot j) g d) (ok : Forward f j g out)
    (tail : List Value) (args : Fin (q.atSlot (f j).dest).n → Code)
    (ha : ∀ i, field f j i = .ok (args i)) :
    ∃ next, Matches (q.atSlot (f j).dest) out next ∧
      ∀ i, Runs (d ++ tail) (args i) (read next i.val) := by
  let a := q.atSlot (f j).dest
  have each : ∀ i : Fin a.n, ∃ w, Runs (d ++ tail) (args i) w ∧ Related (read out i.val) w := by
    intro i
    have h := ha i
    have x := ok.2 i
    unfold field at h
    split at x
    · rename_i on
      obtain ⟨code,e,r⟩ := x
      simp [on,e,pure,Except.pure] at h
      rw [← h]
      exact m.extra e tail r
    · rename_i off
      simp [off,pure,Except.pure] at h
      rw [← h,x]
      exact ⟨_,.absent,.refl⟩
  obtain ⟨val,hval⟩ := Classical.axiomOfChoice each
  have rel := fun i => (hval i).2
  have run := fun i => (hval i).1
  let next := List.ofFn val
  have atI : ∀ i : Fin a.n, read next i.val = val i := by
    intro i
    simp [next,read]
  refine ⟨next,⟨ok.1,⟨by simp [next,a],?_⟩,?_⟩,?_⟩
  · intro i
    rw [atI,← (rel i).live_eq,ok.1.2]
  · intro i
    rw [atI]; exact rel i
  · intro i
    rw [atI]; exact run i

-- Applying a compiled unary operation in an arbitrary caller environment.
def Applies (env : List Value) (op : Code) (x y : Value) :=
  ∃ body cap, Runs env op (.closure true body cap) ∧ Runs (x::cap) body y

def Represents (p : Port t) (j : Slot p.header) (g : List Value) (x : Value) :=
  ∃ d tail, Matches (p.atSlot j) g d ∧ Runs (d ++ tail) (packet p j) x

theorem Represents.isLive {j : Slot p.header} (h : Represents p j g v) : live v = true := by
  obtain ⟨d,tail,_,r⟩ := h
  obtain ⟨_,s,l⟩ := packet_value p j (d ++ tail)
  rw [unique r s]; exact l

theorem stage_sim {f : Switch p q} {j : Slot p.header} {x : Value}
    (m : Represents p j g x) (ok : Forward f j g d)
    (hs : stage f = .ok c) (env : List Value) :
    ∃ y, Applies env c x y ∧ Represents q (f j).dest d y := by
  have l := m.isLive
  obtain ⟨old,tail,hm,hx⟩ := m
  obtain ⟨args,ha,rfl⟩ := stage_ok f hs
  let a := q.atSlot (f j).dest
  let extra := Value.absent :: x :: env
  obtain ⟨next,hn,he⟩ := forward_sim hm ok extra (args j) (ha j)
  obtain ⟨y,hy,_⟩ := packet_value q (f j).dest (next ++ .absent :: (old ++ extra))
  refine ⟨y,⟨_,_,.lam,?_⟩,next,_,hn,hy⟩
  apply deliver p j (stageBody f args) tail hm.2.1 _ _ (by
    intro w h; rw [← unique hx h]; exact .slot rfl l)
  apply spine (List.finRange a.n).reverse (fun i => (modes a.ctx i).live)
    (args j) (fun i => read next i.val) (packet q (f j).dest) he hn.2.1.2
    _ (d := .absent :: (old ++ extra))
  · exact fun _ h => .app .lam .absent rfl h
  · rw [List.map_reverse,List.reverse_reverse,restore hn.2.1]
    exact hy

def opCode : Code := .lam true (.lam true (.lam true
  (.app (.slot 1) (.app (.slot 2) (.slot 0)))))

theorem op_checked : checkedCaller = .ok opCode := by rfl

theorem pipe {f k : Code} {x y z : Value} (lx : live x = true) (ly : live y = true)
    (a : Applies g f x y) (b : Applies g k y z) :
    Applies g (.app (.app opCode f) k) x z := by
  obtain ⟨_,_,rf,af⟩ := a
  obtain ⟨_,_,rk,ak⟩ := b
  exact ⟨_,_,.app (.app .lam rf rfl .lam) rk rfl .lam,
    .app (.slot rfl rfl) (.app (.slot rfl rfl) (.slot rfl lx) lx af) ly ak⟩

theorem simulation (path : Join.Path p q) (last : Slot q.header → Code)
    (emitted : ∀ j, ∃ plan : Plan (q.atSlot j).n, emit plan = some (last j))
    {j : Slot p.header} {x : Value} (m : Represents p j g x)
    (direct : Direct path last j g v) (lower : path.lower (receiver q last) = .ok c)
    (env : List Value) : ∃ w, Applies env c x w ∧ Related v w := by
  induction path generalizing g c x with
  | done p =>
    have l := m.isLive
    obtain ⟨old,tail,hm,hx⟩ := m
    obtain ⟨_,he⟩ := emitted j
    obtain ⟨w,hw,r⟩ := hm.extra he (.absent :: x :: env) direct
    cases lower
    refine ⟨w,⟨_,_,.lam,?_⟩,r⟩
    apply deliver p j last tail hm.2.1 hw
    intro z hz
    rw [← unique hx hz]
    exact .slot rfl l
  | step f rest ih =>
    obtain ⟨out,ok,next⟩ := direct
    cases hf : stage f <;> cases hr : rest.lower (receiver _ last) <;>
      simp [Join.Path.lower,op_checked,hf,hr,pure,Except.pure,bind,Except.bind] at lower
    subst c
    obtain ⟨y,a,r⟩ := stage_sim m ok hf env
    obtain ⟨w,b,rw⟩ := ih last emitted r next hr
    exact ⟨w,pipe m.isLive r.isLive a b,rw⟩

variable {h h' : Header t} {M : Motive h} {M' : Motive h'} {e : Elim h M}
  {s : Elim h' M'} {I : Interface}

-- The terminal branch used by the operational semantics is the one
-- selected by symbolic, typed composition, even when tags change.
theorem Direct.selected (path : Join.Path p q) (last : Slot q.header → Code)
    (a : Input I p) (valid : Frame (p.atSlot a.slot) g)
    (h : Direct path last a.slot g v) :
    ∃ out, Frame (q.atSlot (path.follow a).slot) out ∧
      Runs out (last (path.follow a).slot) v := by
  induction path generalizing g with
  | done => exact ⟨g,valid,h⟩
  | step f rest ih =>
    obtain ⟨d,ok,next⟩ := h
    exact ih last (move a f) ok.1 next

theorem pipeline_correct (path : Join.Path (port s) (port e))
    (a : ModuleBoundary.Case.Call I s) {pkt : Case.Packet h'} {k : Nat}
    {prog : Case.Program e} {vm : Compiled e path}
    (source : Case.compile e = .ok prog) (target : Join.compile e path = .ok vm)
    (ready : Case.prepare k g a = .ok pkt)
    (direct : Direct path prog.code pkt.slot pkt.frame v) :
    let result := exitAt e (path.follow (enter a))
    Accepted I.ctx result.body result.output result.plan ∧
    ∃ w m, Related v w ∧ ∀ n ≥ m, Join.run n vm g a = .ok w := by
  refine ⟨(path.guarantee e (enter a)).1,?_⟩
  obtain ⟨_,valid,m,hm⟩ := prepared a ready
  obtain ⟨x,hx,l⟩ := packet_value (port s) pkt.slot pkt.frame
  have r : Represents (port s) pkt.slot pkt.frame x :=
    ⟨pkt.frame,[],⟨valid,valid,fun _ => .refl⟩,by rw [List.append_nil]; exact hx⟩
  have lower : path.lower (receiver (port e) prog.code) = .ok vm.code := by
    cases hl : path.lower (terminal e prog) <;>
      simp [Join.compile,source,hl,pure,Except.pure,bind,Except.bind] at target
    subst vm
    exact hl
  obtain ⟨w,⟨_,_,op,body⟩,rel⟩ := simulation path prog.code
    (fun j => ⟨_,prog.emitted j⟩) r direct lower pkt.frame
  obtain ⟨b,hb⟩ := (Runs.app op hx l body).eventually
  exact ⟨w,m+b,rel,fun n hn => by
    simp [Join.run,hm n (by omega),hb n (by omega),bind,Except.bind]⟩

end YutaRun.Meaning
