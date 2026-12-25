import YutaRun.Inline

namespace YutaRun.Readiness
open YutaCore YutaUsage ModuleBoundary YutaRun.Meaning YutaRun.Binding

-- Weakest pointwise condition for existence of a fresh destination frame.
def Produces (g : List Value) (p : Plan n) :=
  ∃ c v, emit p = some c ∧ Runs g c v ∧ live v = true

variable {I J : Interface} {g d : List Value} {f : Component I J}

def Total (f : Component I J) (g : List Value) :=
  ∀ i, (modes J.ctx i).live = true → Produces g (f.plan i)

-- For one client, only slots read by its plan matter. Unread slots here
-- are unconstrained. This witness need not be a complete interface frame.
theorem demand_iff {n m : Nat} (p : Plan n) (s : Plan.Images n m) :
    (∃ d, Ready d g p s) ↔ ∀ i, p.reads i = true → Produces g (s i) := by
  constructor
  · rintro ⟨_,h⟩ i hi
    obtain ⟨l,_,e,r⟩ := h i hi
    exact ⟨_,_,e,r,l⟩
  · intro h
    have each : ∀ i, ∃ v, p.reads i = true →
        live v = true ∧ ∃ c, emit (s i) = some c ∧ Runs g c v := by
      intro i
      cases e : p.reads i with
      | false => exact ⟨.absent,by simp⟩
      | true =>
        obtain ⟨_,v,hc,r,l⟩ := h i e
        exact ⟨v,fun _ => ⟨l,_,hc,r⟩⟩
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice each
    exact ⟨List.ofFn v,fun i hi => by simpa [Meaning.read] using hv i hi⟩

theorem total_iff : Total f g ↔ ∃ d, Frame J d ∧ Supplies f g d := by
  constructor
  · intro h
    have each : ∀ i : Fin J.n, ∃ v, live v = (modes J.ctx i).live ∧
        ((modes J.ctx i).live = true → ∃ c, emit (f.plan i) = some c ∧ Runs g c v) := by
      intro i
      cases e : (modes J.ctx i).live with
      | false => exact ⟨.absent,rfl,by simp⟩
      | true =>
        obtain ⟨c,v,he,r,l⟩ := h i e
        exact ⟨v,l,fun _ => ⟨c,he,r⟩⟩
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice each
    have atI (i : Fin J.n) : read (List.ofFn v) i.val = v i := by simp [Meaning.read]
    refine ⟨List.ofFn v,⟨by simp,fun i => by rw [atI]; exact (hv i).1⟩,?_⟩
    intro i on
    rw [atI]
    exact ⟨(hv i).1.trans on,(hv i).2 on⟩
  · rintro ⟨d,_,s⟩ i on
    obtain ⟨l,c,e,r⟩ := s i on
    exact ⟨c,_,e,r,l⟩

theorem unique_frame {w : List Value} (fd : Frame J d) (sd : Supplies f g d)
    (fw : Frame J w) (sw : Supplies f g w) : d = w := by
  have same (i : Fin J.n) : read d i.val = read w i.val := by
    cases e : (modes J.ctx i).live with
    | false =>
      have off {x : Value} (h : live x = false) : x = .absent := by
        cases x <;> first | rfl | contradiction
      exact (off ((fd.2 i).trans e)).trans (off ((fw.2 i).trans e)).symm
    | true =>
      obtain ⟨_,c,hc,r⟩ := sd i e
      obtain ⟨_,b,hb,u⟩ := sw i e
      rw [hc] at hb
      cases hb
      exact unique r u
  exact (restore fd).symm.trans ((congrArg (List.map · (List.finRange J.n)) (funext same)).trans (restore fw))

theorem supplies_ready {p : Plan J.n} {t A : Term J.n}
    (s : Supplies f g d) (a : Accepted J.ctx t A p) : Ready d g p f.plan := by
  intro i hi
  apply s
  cases e : (modes J.ctx i).live
  · rw [a.silent i e] at hi; contradiction
  · rfl

theorem ready_all (h : Total f g) :
    ∃ d, Frame J d ∧ ∀ {t A : Term J.n} {p}, Accepted J.ctx t A p → Ready d g p f.plan := by
  obtain ⟨w,hw,s⟩ := total_iff.mp h
  exact ⟨w,hw,fun a => supplies_ready s a⟩

-- Code already in value form needs no hypothesis about calling a function.
inductive Immediate (I : Interface) : Code → Bool → Prop where
  | slot (i : Fin I.n) : (modes I.ctx i).live = true → Immediate I (.slot i.val) true
  | lam : Immediate I (.lam b c) true
  | absent : Immediate I .absent false
  | pair : Immediate I a l → Immediate I b r → Immediate I (.pair a b) true

theorem Immediate.run {c : Code} {b : Bool} (imm : Immediate I c b) (env : Frame I g) :
    ∃ v, Runs g c v ∧ live v = b := by
  induction imm with
  | slot i h =>
    have l := (env.2 i).trans h
    exact ⟨_,read_ok l,l⟩
  | lam => exact ⟨_,.lam,rfl⟩
  | absent => exact ⟨_,.absent,rfl⟩
  | pair _ _ l r =>
    obtain ⟨_,ha,_⟩ := l
    obtain ⟨_,hb,_⟩ := r
    exact ⟨_,.pair ha hb,rfl⟩

theorem values (env : Frame I g)
    (h : ∀ i, (modes J.ctx i).live = true → ∃ c, emit (f.plan i) = some c ∧ Immediate I c true) :
    Total f g := by
  intro i on
  obtain ⟨_,e,a⟩ := h i on
  obtain ⟨_,r,l⟩ := a.run env
  exact ⟨_,_,e,r,l⟩

theorem identity (env : Frame I g) : Total (ident I) g :=
  values env (fun i hi => ⟨_,rfl,.slot i hi⟩)

-- A sufficient runtime fragment. These contracts classify projected
-- code independently of the dependent typing and linear budget checks.
inductive Ty where
  | off | data | pair (a b : Ty) | fn (a b : Ty)

def Ty.on : Ty → Bool
  | .off => false
  | _ => true

def Models : Ty → Value → Prop
  | .off, v => v = .absent
  | .data, v => live v = true
  | .pair a b, v => ∃ x y, v = .pair x y ∧ Models a x ∧ Models b y
  | .fn a b, v => ∃ c env, v = .closure a.on c env ∧
      ∀ x, Models a x → ∃ y, Runs (x::env) c y ∧ Models b y

theorem Models.mode {a : Ty} {x : Value} (h : Models a x) : live x = a.on := by
  cases a with
  | off => rw [Models] at h; subst x; rfl
  | data => exact h
  | pair | fn => rw [Models] at h; obtain ⟨_,_,rfl,_⟩ := h; rfl

abbrev Scope := Nat → Ty
def cons (a : Ty) (s : Scope) : Scope := fun i => Nat.casesOn i a s
def FitsEnv (s : Scope) (g : List Value) := ∀ i, Models (s i) (read g i)

theorem FitsEnv.push {s : Scope} {a x} (h : FitsEnv s g) (v : Models a x) :
    FitsEnv (cons a s) (x::g) := by
  intro i
  cases i with
  | zero => exact v
  | succ i => exact h i

inductive Checks : Scope → Code → Ty → Prop where
  | var : (s i).on = true → Checks s (.slot i) (s i)
  | absent : Checks s .absent .off
  | lam : Checks (cons a s) c b → Checks s (.lam a.on c) (.fn a b)
  | app : Checks s op (.fn a b) → Checks s u a → Checks s (.app op u) b
  | pair : Checks s u a → Checks s v b → Checks s (.pair u v) (.pair a b)
  | split : Checks s r (.pair a b) → Checks (cons b (cons a s)) c t → Checks s (.split r c) t

theorem fundamental {s c t} (h : Checks s c t) (env : FitsEnv s g) :
    ∃ v, Runs g c v ∧ Models t v := by
  induction h generalizing g with
  | @var s i on => exact ⟨_,read_ok ((env i).mode.trans on),env i⟩
  | absent => exact ⟨_,.absent,rfl⟩
  | lam _ ih => exact ⟨_,.lam,_,_,rfl,fun _ hx => ih (env.push hx)⟩
  | app _ _ f u =>
    obtain ⟨_,hf,m⟩ := f env
    rw [Models] at m
    obtain ⟨_,_,rfl,call⟩ := m
    obtain ⟨x,hx,mx⟩ := u env
    obtain ⟨_,hy,my⟩ := call x mx
    exact ⟨_,.app hf hx mx.mode hy,my⟩
  | pair _ _ a b =>
    obtain ⟨_,hx,mx⟩ := a env
    obtain ⟨_,hy,my⟩ := b env
    exact ⟨_,.pair hx hy,_,_,rfl,mx,my⟩
  | split _ _ a b =>
    obtain ⟨_,hx,m⟩ := a env
    rw [Models] at m
    obtain ⟨_,_,rfl,l,r⟩ := m
    obtain ⟨_,hy,my⟩ := b ((env.push l).push r)
    exact ⟨_,.split hx hy,my⟩

structure Profile (I : Interface) where
  ty : Scope
  mode : ∀ i : Fin I.n, (ty i.val).on = (modes I.ctx i).live
  outside : ∀ i ≥ I.n, ty i = .off

def Realizes (s : Profile I) (g : List Value) := g.length = I.n ∧ FitsEnv s.ty g

def Projects (f : Component I J) (s : Profile I) (u : Profile J) :=
  ∀ i, (modes J.ctx i).live = true →
    ∃ c, emit (f.plan i) = some c ∧ Checks s.ty c (u.ty i.val)

theorem realize {s : Profile I} {u : Profile J} (e : Projects f s u)
    (env : Realizes s g) : ∃ d, Frame J d ∧ Supplies f g d ∧ Realizes u d := by
  have total : Total f g := by
    intro i on
    obtain ⟨_,ec,hc⟩ := e i on
    obtain ⟨_,r,m⟩ := fundamental hc env.2
    exact ⟨_,_,ec,r,m.mode.trans ((u.mode i).trans on)⟩
  obtain ⟨d,fr,sd⟩ := total_iff.mp total
  refine ⟨d,fr,sd,fr.1,?_⟩
  intro i
  by_cases hi : i < J.n
  · let j : Fin J.n := ⟨i,hi⟩
    cases on : (modes J.ctx j).live with
    | true =>
      obtain ⟨_,ec,hc⟩ := e j on
      obtain ⟨_,r,m⟩ := fundamental hc env.2
      obtain ⟨_,_,eq,run⟩ := sd j on
      rw [ec] at eq; cases eq
      rwa [unique r run] at m
    | false =>
      have off := (u.mode j).trans on
      have missing := (fr.2 j).trans on
      change Models (u.ty j.val) (read d j.val)
      cases a : u.ty j.val <;> rw [a] at off <;> try contradiction
      cases b : read d j.val <;> rw [b] at missing <;> first | rfl | contradiction
  · rw [u.outside i (by omega),Models]
    simp [Meaning.read,List.getElem?_eq_none (show d.length ≤ i by rw [fr.1]; omega)]

theorem derived {s : Profile I} {u : Profile J} (e : Projects f s u)
    (env : Realizes s g) :
    ∃ d, Realizes u d ∧ ∀ {t A : Term J.n} {p}, Accepted J.ctx t A p → Ready d g p f.plan := by
  obtain ⟨d,_,sd,hd⟩ := realize e env
  exact ⟨d,hd,fun a => supplies_ready sd a⟩

open YutaCore.Case ModuleBoundary.Join
variable {t : Family.Table} {p q : Port t}

-- Only a local contract at each edge and a check of each final branch.
abbrev Profiles (p : Port t) := (j : Slot p.header) → Profile (p.atSlot j)

def Certified : {p q : Port t} → Join.Path p q → Profiles p → (Slot q.header → Code) → Prop
  | _, _, .done _, s, last => ∀ j, ∃ a, Checks (s j).ty (last j) a
  | _, _, .step stage rest, s, last =>
    ∃ u, (∀ j, Projects (stage j).send (s j) (u (stage j).dest)) ∧ Certified rest u last

theorem execute {path : Join.Path p q} {s : Profiles p} {last : Slot q.header → Code}
    (h : Certified path s last) (j : Slot p.header) (env : Realizes (s j) g) :
    ∃ v, Direct path last j g v := by
  induction path generalizing g with
  | done =>
    obtain ⟨_,hc⟩ := h j
    obtain ⟨v,r,_⟩ := fundamental hc env.2
    exact ⟨v,r⟩
  | step stage rest ih =>
    obtain ⟨u,edges,tail⟩ := h
    obtain ⟨d,fr,sd,hd⟩ := realize (edges j) env
    obtain ⟨v,r⟩ := ih tail (stage j).dest hd
    refine ⟨v,d,⟨fr,?_⟩,r⟩
    intro i
    split
    · rename_i on; exact (sd i on).2
    · rename_i off
      have l := fr.2 i
      cases h : read d i.val <;> rw [h] at l <;> first | rfl | exact False.elim (off l.symm)

private theorem batch {α : Type} (f : Nat → α → E Value) (v : α → Value)
    (each : ∀ i, ∃ k, ∀ n ≥ k, f n i = .ok (v i)) (xs : List α) :
    ∃ k, ∀ n ≥ k, xs.mapM (f n) = .ok (xs.map v) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨a,ha⟩ := each i
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,fun n hn => ?_⟩
    rw [List.mapM_cons,ha n (by omega),hb n (by omega)]
    rfl

variable {h h' : Header t} {M : Motive h} {M' : Motive h'}
  {s : Elim h M} {e : Elim h' M'}

theorem prepare (a : ModuleBoundary.Case.Call I s) (len : g.length = I.n)
    (fr : Frame (ModuleBoundary.Case.face s a.slot) d) (sd : Supplies a.frame g d) :
    ∃ k pkt, Case.prepare k g a = .ok pkt ∧ pkt.frame = d := by
  let J := ModuleBoundary.Case.face s a.slot
  have each (i : Fin J.n) : ∃ k, ∀ n ≥ k, Case.load n g a i = .ok (read d i.val) := by
    cases on : (modes J.ctx i).live with
    | false =>
      have off := (fr.2 i).trans on
      have eq : read d i.val = .absent := by
        cases h : read d i.val <;> rw [h] at off <;> first | rfl | contradiction
      rw [eq]
      exact ⟨0,fun n _ => Case.load_erased n g a i on⟩
    | true =>
      obtain ⟨l,c,hc,r⟩ := sd i on
      obtain ⟨k,hk⟩ := r.eventually
      refine ⟨k,fun n hn => ?_⟩
      unfold Case.load
      rw [ite_eq_left on]; simp only [hc,hk n hn]
      cases eq : read d i.val <;> rw [eq] at l <;> first | rfl | contradiction
  obtain ⟨k,hk⟩ := batch (fun n => Case.load n g a) (fun i => read d i.val)
    each (List.finRange J.n).reverse
  have eq := hk k (by omega)
  unfold J at eq
  rw [List.map_reverse,restore fr] at eq
  refine ⟨k,?_⟩
  simp [Case.prepare,len,eq,bind,Except.bind,pure,Except.pure]

theorem complete (a : ModuleBoundary.Case.Call I s) (path : Join.Path (port s) (port e))
    {src : Case.Program e} {vm : Join.Compiled e path}
    (source : Case.compile e = .ok src) (target : Join.compile e path = .ok vm)
    {input : Profile I} {ports : Profiles (port s)}
    (first : Projects a.frame input (ports a.slot))
    (stages : Certified path ports src.code) (env : Realizes input g) :
    ∃ c x y n, emit (exitAt e (path.follow (enter a))).plan = some c ∧
      Obs x y ∧ ∀ l ≥ n, eval l g c = .ok x ∧ Join.run l vm g a = .ok y := by
  obtain ⟨d,fr,sd,hd⟩ := realize first env
  obtain ⟨k,pkt,ok,eq⟩ := prepare a env.1 fr sd
  have hs := (prepared a ok).1
  have valid : Realizes (ports pkt.slot) pkt.frame := by rw [eq,hs]; exact hd
  obtain ⟨v,run⟩ := execute stages pkt.slot valid
  obtain ⟨c,x,y,n,hc,_,r,l⟩ := triangle path a source target ok run
  exact ⟨c,x,y,n,hc,r,l⟩

end YutaRun.Readiness
