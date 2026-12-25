import YutaRun.Substitute

namespace YutaRun.Binding
open YutaCore YutaUsage YutaCore.Case ModuleBoundary ModuleBoundary.Join YutaRun.Meaning

def Obs (x y : Value) := ∀ (client : Code) (env : List Value) (o : Origin) (b : UInt8),
    (∃ k, eval k (x::env) client = .ok (.atom o b)) ↔
    (∃ k, eval k (y::env) client = .ok (.atom o b))

def Agrees (P Q : Value → Prop) :=
  (∀ x, P x → ∃ y, Q y ∧ Obs x y) ∧ (∀ y, Q y → ∃ x, P x ∧ Obs y x)

theorem Agrees.chain {P Q R : Value → Prop} (a : Agrees P Q) (b : Agrees Q R) :
    Agrees P R := by
  have step {U V W : Value → Prop} (f : ∀ x, U x → ∃ y, V y ∧ Obs x y)
      (g : ∀ y, V y → ∃ z, W z ∧ Obs y z) (x) (hx : U x) : ∃ z, W z ∧ Obs x z := by
    obtain ⟨y,hy,l⟩ := f x hx
    obtain ⟨z,hz,r⟩ := g y hy
    exact ⟨z,hz,fun c e o i => (l c e o i).trans (r c e o i)⟩
  exact ⟨step a.1 b.1,step b.2 a.2⟩

variable {t : Family.Table} {p q : Port t} {I J : Interface}
  {g d : List Value} {a : Code}

def Supplies (f : Component I J) (g d : List Value) :=
  ∀ i, (modes J.ctx i).live = true → live (read d i.val) = true ∧
    ∃ c, emit (f.plan i) = some c ∧ Runs g c (read d i.val)

def Silent (I : Interface) (b : Plan I.n) :=
  ∀ i, (modes I.ctx i).live = false → b.reads i = false

theorem inline_one {b : Plan J.n} {f : Component I J}
    (emitB : emit b = some a) (silent : Silent J b) (args : Supplies f g d) :
    ∃ c, emit (b.replace f.plan) = some c ∧ Agrees (Runs d a) (Runs g c) := by
  have ready : Ready d g b f.plan := by
    intro i hi
    apply args
    cases e : (modes J.ctx i).live
    · rw [silent i e] at hi; contradiction
    · rfl
  obtain ⟨c,hc,l,r⟩ := substitute emitB ready
  refine ⟨c,hc,?_,?_⟩
  · intro x hx
    obtain ⟨_,h,s⟩ := l x hx
    exact ⟨_,h,s.observe⟩
  · intro y hy
    obtain ⟨_,h,s⟩ := r y hy
    exact ⟨_,h,s.observe⟩

def flat (path : Join.Path p q) (last : (j : Slot q.header) → Plan (q.atSlot j).n)
    (j : Slot p.header) :=
  let dst := path.follow (I := p.atSlot j) ⟨j,ident _⟩
  (last dst.slot).replace dst.frame.plan

theorem flat_input (path : Join.Path p q) (last : (j : Slot q.header) → Plan (q.atSlot j).n)
    (a : Input I p) :
    (flat path last a.slot).replace a.frame.plan =
      (last (path.follow a).slot).replace (path.follow a).frame.plan := by
  have h := path.substitute a.frame (I := p.atSlot a.slot) ⟨a.slot,ident _⟩
  rw [right_id] at h
  unfold flat
  change _ = (last (path.follow ⟨a.slot,a.frame⟩).slot).replace
    (path.follow (I := I) ⟨a.slot,a.frame⟩).frame.plan
  rw [h,Plan.replace_comp]
  rfl

def Supported (q : Port t) (last : (j : Slot q.header) → Plan (q.atSlot j).n) :=
  ∀ {I : Interface} (a : Input I q), Silent I ((last a.slot).replace a.frame.plan)

-- Supply of all intermediate frames, without assuming the final branch terminates.
def Prepared : {p q : Port t} → Join.Path p q → Slot p.header → List Value → List Value → Prop
  | _, _, .done _, _, g, d => g = d
  | _, _, .step f rest, j, g, d =>
    ∃ next, Forward f j g next ∧ Prepared rest (f j).dest next d

theorem flatten (path : Join.Path p q) (last : (j : Slot q.header) → Plan (q.atSlot j).n)
    (code : Slot q.header → Code) (he : ∀ j, emit (last j) = some (code j))
    (silent : Supported q last) (j : Slot p.header) (ready : Prepared path j g d) :
    ∃ c, emit (flat path last j) = some c ∧
      Agrees (Runs d (code (path.follow (I := p.atSlot j) ⟨j,ident _⟩).slot)) (Runs g c) := by
  induction path generalizing g with
  | done =>
    change g = d at ready
    subst d
    refine ⟨code j,?_,fun x r => ⟨x,r,fun _ _ _ _ => Iff.rfl⟩,
      fun x r => ⟨x,r,fun _ _ _ _ => Iff.rfl⟩⟩
    simpa [flat,Join.Path.follow,ident] using he j
  | step f rest ih =>
    obtain ⟨next,ok,more⟩ := ready
    obtain ⟨c,hc,agree⟩ := ih last code he silent (f j).dest more
    have args : Supplies (f j).send g next := by
      intro i hi
      have x := ok.2 i
      rw [ite_eq_left hi] at x
      exact ⟨(ok.1.2 i).trans hi,x⟩
    have off : Silent _ (flat rest last (f j).dest) :=
      silent (rest.follow ⟨(f j).dest,ident _⟩)
    obtain ⟨v,hv,r⟩ := inline_one hc off args
    let src : Input _ _ := ⟨(f j).dest,(f j).send⟩
    have h := rest.substitute src.frame (I := _) ⟨src.slot,ident _⟩
    rw [right_id] at h
    rw [flat_input rest last src] at hv
    refine ⟨v,?_,?_⟩
    · simp only [flat,Join.Path.follow,move]
      erw [left_id (f j).send]
      exact hv
    · simp only [Join.Path.follow,move,left_id]
      rw [h]
      exact agree.chain r

variable {h h' : Header t} {M : Motive h} {M' : Motive h'}
  {e : Elim h M} {s : Elim h' M'} {k : Nat}

private theorem batch {α : Type} (f : α → E Value) {xs : List α} {ys : List Value}
    (ok : xs.mapM f = .ok ys) :
    ys = xs.map (fun i => (f i).toOption.getD .absent) ∧
    ∀ i ∈ xs, f i = .ok ((f i).toOption.getD .absent) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases a : f x <;> cases b : xs.mapM f <;>
      simp [a,b,pure,Except.pure,bind,Except.bind] at ok
    obtain ⟨q,l⟩ := ih b
    subst ys
    refine ⟨by simp [a,q,Except.toOption],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|r
    · rw [a]; rfl
    · exact l i r

theorem inputs (a : ModuleBoundary.Case.Call I s) {pkt : Case.Packet h'}
    (ok : Case.prepare k g a = .ok pkt) : Supplies a.frame g pkt.frame := by
  unfold Case.prepare at ok
  cases l : g.length == I.n <;> simp [l,bind,Except.bind,pure,Except.pure] at ok
  cases er : (List.finRange (ModuleBoundary.Case.face s a.slot).n).reverse.mapM
    (Case.load k g a) with
  | error => simp [er] at ok
  | ok ys =>
    simp [er] at ok
    subst pkt
    obtain ⟨eq,r⟩ := batch _ er
    intro i hi
    have u := r i (by simp)
    have hp : Case.load k g a i = .ok (read ys.reverse i.val) := by
      rw [eq,← List.map_reverse,List.reverse_reverse]
      simpa [Meaning.read,List.getElem?_eq_getElem (show i.val < ((List.finRange
        (ModuleBoundary.Case.face s a.slot).n).map (fun j => (Case.load k g a j).toOption.getD .absent)).length by simp)] using u
    change live (read ys.reverse i.val) = true ∧ _
    unfold Case.load at hp
    rw [ite_eq_left hi] at hp
    cases ec : emit (a.frame.plan i) with
    | none => rw [ec] at hp; contradiction
    | some c =>
      cases ev : eval k g c with
      | error => simp [ec,ev,bind,Except.bind] at hp
      | ok x =>
        cases x <;> simp [ec,ev,bind,Except.bind,pure,Except.pure] at hp <;>
          exact ⟨by rw [← hp]; rfl,c,rfl,by simpa [hp] using of_eval ev⟩

theorem route (path : Join.Path p q) (code : Slot q.header → Code) (j : Slot p.header)
    (ready : Prepared path j g d) (v : Value) :
    Runs d (code (path.follow (I := p.atSlot j) ⟨j,ident _⟩).slot) v →
      Direct path code j g v := by
  induction path generalizing g with
  | done => change g = d at ready; subst d; exact id
  | step f rest ih =>
    obtain ⟨next,ok,more⟩ := ready
    intro hv
    refine ⟨next,ok,ih code (f j).dest more ?_⟩
    have h := rest.substitute (f j).send (I := _) ⟨(f j).dest,ident _⟩
    rw [right_id] at h
    simp only [Join.Path.follow,move,left_id] at hv
    rw [h] at hv
    exact hv

theorem decompose (path : Join.Path p q) (code : Slot q.header → Code) (j : Slot p.header)
    {v : Value} (r : Direct path code j g v) :
    ∃ d, Prepared path j g d ∧
      Runs d (code (path.follow (I := p.atSlot j) ⟨j,ident _⟩).slot) v := by
  induction path generalizing g with
  | done => exact ⟨g,rfl,r⟩
  | step f rest ih =>
    obtain ⟨next,ok,more⟩ := r
    obtain ⟨out,ho,run⟩ := ih code (f j).dest more
    refine ⟨out,⟨next,ok,ho⟩,?_⟩
    have h := rest.substitute (f j).send (I := _) ⟨(f j).dest,ident _⟩
    rw [right_id] at h
    simp only [Join.Path.follow,move,left_id]
    rw [h]
    exact run

theorem checked (path : Join.Path (port s) (port e)) (a : ModuleBoundary.Case.Call I s)
    (prog : Case.Program e) {pkt : Case.Packet h'} (ok : Case.prepare k g a = .ok pkt)
    (ready : Prepared path pkt.slot pkt.frame d) :
    ∃ c, emit (exitAt e (path.follow (enter a))).plan = some c ∧
      Agrees (Runs d (prog.code (path.follow (I := (port s).atSlot pkt.slot)
        ⟨pkt.slot,ident _⟩).slot)) (Runs g c) := by
  let last := fun j => (e.arm j).plan
  have sup : Supported (port e) last := fun i => (exitAt e i).noLeak
  obtain ⟨c,hc,ag⟩ := flatten path last prog.code prog.emitted sup pkt.slot ready
  have slot := (prepared a ok).1
  rw [slot] at hc ag ⊢
  have off : Silent _ (flat path last a.slot) :=
    sup (path.follow ⟨a.slot,ident _⟩)
  obtain ⟨out,ho,r⟩ := inline_one hc off (inputs a ok)
  erw [flat_input path last (enter a)] at ho
  exact ⟨out,ho,ag.chain r⟩

-- A successful strict evaluation itself supplies the required witnesses.
theorem triangle (path : Join.Path (port s) (port e)) (a : ModuleBoundary.Case.Call I s)
    {prog : Case.Program e} {vm : Join.Compiled e path} {pkt : Case.Packet h'} {v : Value}
    (source : Case.compile e = .ok prog) (target : Join.compile e path = .ok vm)
    (ok : Case.prepare k g a = .ok pkt)
    (direct : Direct path prog.code pkt.slot pkt.frame v) :
    ∃ c x y n, emit (exitAt e (path.follow (enter a))).plan = some c ∧
      Obs v x ∧ Obs x y ∧ ∀ l ≥ n, eval l g c = .ok x ∧ Join.run l vm g a = .ok y := by
  obtain ⟨_,ready,run⟩ := decompose path prog.code pkt.slot direct
  obtain ⟨c,hc,ag⟩ := checked path a prog ok ready
  obtain ⟨x,hx,rx⟩ := ag.1 _ run
  obtain ⟨m,hm⟩ := hx.eventually
  obtain ⟨_,y,n,ry,hn⟩ := pipeline_correct path a source target ok direct
  exact ⟨c,x,y,m+n,hc,rx,fun client env o b =>
    (rx client env o b).symm.trans (ry.observe client env o b),
    fun l hl => ⟨hm l (by omega),hn l (by omega)⟩⟩

theorem recover (path : Join.Path (port s) (port e)) (a : ModuleBoundary.Case.Call I s)
    (prog : Case.Program e) {pkt : Case.Packet h'} {v : Value} {l : Nat}
    (ok : Case.prepare k g a = .ok pkt)
    (ready : Prepared path pkt.slot pkt.frame d)
    (hc : emit (exitAt e (path.follow (enter a))).plan = some c)
    (run : eval l g c = .ok v) :
    ∃ x, Direct path prog.code pkt.slot pkt.frame x ∧ Obs v x := by
  obtain ⟨out,hout,ag⟩ := checked path a prog ok ready
  rw [hc] at hout
  cases hout
  obtain ⟨x,hx,rx⟩ := ag.2 _ (of_eval run)
  exact ⟨x,route path prog.code pkt.slot ready x hx,rx⟩

end YutaRun.Binding
