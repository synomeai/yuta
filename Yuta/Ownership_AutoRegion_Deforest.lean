import Yuta.Ownership_AutoRegion_Chain

/-! Fuse a list producer and its consumer using Machine.dispatchAt itself.
There is no runtime stream, intermediate list or new instruction. -/
namespace AutoRegion.Deforest
open Surface.Machine Yuta.Term Yuta.Metatheory Fusion

-- A partial slot renaming. Missing slots are precisely the values which
-- will not exist (e.g. the mapped tail). Do not rewrite escaping closures.
abbrev Slots := Nat → Option Nat
def Fits (ρ : Slots) (g h : List Value) :=
  ∀ (i j : Nat), ρ i = some j → g[i]? = h[j]?

def move (ρ : Slots) : Nat → Code → Option Code
  | 0,_ => none
  | t+1,c => do
    let go := move ρ t
    match c with
    | .slot i => return .slot (← ρ i)
    | .absent => some .absent
    | .call f x => return .call (← go f) (← go x)
    | .node k j xs => return .node k j (← xs.mapM go)
    | .pair l r x y => return .pair l r (← go x) (← go y)
    | .elim rs arms x =>
      if rs.all List.isEmpty then return .elim rs (← arms.mapM go) (← go x)
      else none
    | _ => none

theorem moved {ρ t c b g h} (p : move ρ t c = some b) (s : Fits ρ g h) (n) :
    Keeps (evalAt n g c) (evalAt n h b) := by
  induction t generalizing c b n with
  | zero => contradiction
  | succ t ih =>
    cases n with
    | zero => intro v e; contradiction
    | succ n =>
      cases c with
      | slot i =>
        simp [move,Option.bind_eq_some_iff] at p
        obtain ⟨j,m,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1),Code.layer,lookupSlot,s i j m]
        exact .refl
      | absent => simp [move] at p; subst b; exact .refl
      | node k j xs =>
        simp [move,Option.bind_eq_some_iff] at p
        obtain ⟨ys,m,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1)]
        exact (Cross.mappedEval (d := 0) m (fun _ _ eq => ih eq n)).bind fun _ => .refl
      | pair | call =>
        simp [move,Option.bind_eq_some_iff] at p
        obtain ⟨a,ha,b,hb,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1)]
        exact (ih ha n).bind fun _ => (ih hb n).bind fun _ => .refl
      | elim rs arms x =>
        simp [move,Option.bind_eq_some_iff] at p
        obtain ⟨cond,bs,m,y,q,rfl⟩ := p
        simp only [evalAt,evalWith.eq_def strict (n+1)]
        exact (ih q n).bind (Cross.flat (d := 0) (by simpa using cond) m
          (fun k _ _ eq => ih eq k))
      | _ => contradiction

-- Slot numbers of globals change because the two functions may have
-- been defined in different frames. The caller contains both frames.
def baseSlots (j : Nat) : Slots
  | 0 => none
  | i+1 => some (j+1+i+1)
def mapSlots (j : Nat) (recurs : Bool) : Slots
  | 2 => some (if recurs then 2 else 1)
  | i+4 => some (j+1+i+(if recurs then 4 else 3))
  | _ => none
def foldSlots (j : Nat) : Slots
  | 0 => some 1
  | 2 => some 0
  | i+4 => some (j+1+i+5)
  | _ => none
def firstSlots (j : Nat) : Slots
  | 1 => some 0
  | i+3 => some (j+1+i+4)
  | _ => none

theorem baseFits (g : List Value) (j a x) :
    Fits (baseSlots j) (a::g.drop (j+1)) (x::g) := by
  intro i k e
  cases i <;> simp [baseSlots] at e
  subst k; simp

theorem headFits (g : List Value) (j v t x a u z y) :
    Fits (mapSlots j true) (v::t::x::a::g.drop (j+1)) (u::z::x::y::g) := by
  intro i k e
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [mapSlots] at e <;> subst k <;> simp

theorem shortFits (g : List Value) (j v t x a z y) :
    Fits (mapSlots j false) (v::t::x::a::g.drop (j+1)) (z::x::y::g) := by
  intro i k e
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [mapSlots] at e <;> subst k <;> simp

theorem stepFits (g : List Value) (j r t x a z w y) :
    Fits (foldSlots j) (r::t::x::a::g.drop (j+1)) (x::r::z::w::y::g) := by
  intro i k e
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [foldSlots] at e <;> subst k <;> simp

theorem firstFits (g : List Value) (j t x a z w y) :
    Fits (firstSlots j) (t::x::a::g.drop (j+1)) (x::z::w::y::g) := by
  intro i k e
  match i with
  | 0 | 1 | 2 | _+3 => simp [firstSlots] at e <;> subst k <;> simp

-- End / Next(head,tail). The recursive bit requests the tail result.
def routes (r : Bool) := [[],[false,r]]
def arms (r : Bool) (z b : Code) := [z,Code.fn (.fn (if r then .fn b else b))]
def run (r : Bool) (n : Nat) (g : List Value) (z b : Code) :=
  dispatchAt n g (routes r) (arms r z b)

theorem nilRun (r n g z b k) :
    run r (n+1) g z b (.node k 0 []) = evalAt n g z := by
  rw [run,Cut.select (rs := routes r) (bs := arms r z b) (j := 0)
    (bits := []) (arm := z) rfl rfl]
  simp [Cut.row,feed]

theorem consRun (n g z b k x xs) :
    run true (n+2) g z b (.node k 1 [x,xs]) = (do
      let v ← run true (n+1) g z b xs
      evalAt (n+1) (v::xs::x::g) b) := by
  rw [run,Cut.select (rs := routes true) (bs := arms true z b) (j := 1)
    (bits := [false,true]) (arm := .fn (.fn (.fn b))) rfl rfl]
  simp [Cut.row,run,evalAt,evalWith.eq_def strict (n+1),feed,Eval.field,enter,Eval.beta]

theorem shortRun (n g z b k x xs) :
    run false (n+2) g z b (.node k 1 [x,xs]) = evalAt (n+1) (xs::x::g) b := by
  rw [run,Cut.select (rs := routes false) (bs := arms false z b) (j := 1)
    (bits := [false,false]) (arm := .fn (.fn (b))) rfl rfl]
  simp [Cut.row,evalAt,evalWith.eq_def strict (n+1),feed,Eval.field,enter,Eval.beta]

def start (k : String) := Code.node k 0 []
def push (k : String) (f : Code) := Code.node k 1 [f,.slot 0]
-- Preserve the ordinary call shape for g (f x). This also lets DPS put
-- f's result in the call's private arena if g does not retain it.
def bindHead (f : Code) : Code → Code
  | .call (.slot (j+1)) (.slot 0) => .call (.slot j) f
  | b => .call (.fn b) f

inductive Spine : Value → Prop where
  | nil : Spine (.node k 0 [])
  | cons : Spine t → Spine (.node k 1 [x,t])

theorem built {n g k j f xs v}
    (h : evalAt (n+1) (xs::g) (.node k j [f,.slot 0]) = .ok v) :
    ∃ y, evalAt n (xs::g) f = .ok y ∧ v = .node k j [y,xs] := by
  cases n with
  | zero => simp [evalAt,evalWith,List.mapM_cons,bindOK] at h
  | succ n =>
    simp only [evalAt,evalWith.eq_def strict (n+2),List.mapM_cons,List.mapM_nil,bindOK,pureOK] at h
    obtain ⟨_,⟨y,e,_,⟨_,u,_,rfl,rfl⟩,rfl⟩,rfl⟩ := h
    simp [evalWith,pureOK] at u
    subst_vars
    exact ⟨_,e,rfl⟩

theorem bound {n g f b x v} (h : evalAt n g f = .ok x)
    (e : evalAt (n+1) (x::g) b = .ok v) :
    evalAt (n+2) g (bindHead f b) = .ok v := by
  unfold bindHead
  split
  · cases n with
    | zero => contradiction
    | succ n =>
      simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1),
        Code.layer,lookupSlot,Eval.binary,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,pure_bind] at e
      simp only [evalAt,evalWith.eq_def strict (n+3),evalWith.eq_def strict (n+2) g (.slot _),
        Code.layer,lookupSlot,Eval.binary,pure_bind,bindOK]
      refine ⟨x,(evalNext _).1 _ _ _ h,?_⟩
      rename_i j
      cases r : g[j]?.getD .absent <;> rw [r] at e
      all_goals first | exact e | exact (evalNext _).1 _ _ _ e
  · simp only [evalAt,evalWith.eq_def strict (n+2),bindOK]
    exact ⟨.fn g b,by simp [evalWith,pureOK],x,(evalNext _).1 _ _ _ h,e⟩

-- The same induction covers a full fold and an observer that stops at
-- the first constructor. Only the former needs the induction hypothesis.
theorem fuse {g : List Value} {i j d r z f b z' f' b' k}
    (base : move (baseSlots j) d z = some z')
    (head : move (mapSlots i r) d f = some f')
    (step : move (if r then foldSlots j else firstSlots j) d b = some b')
    {xs} (sp : Spine xs) {n a u w} :
    Cut.Composes (run true n (a::g.drop (i+1)) (start k) (push k f))
      (run r n (u::g.drop (j+1)) z b) (run r (n+1) (w::g) z' (bindHead f' b')) xs := by
  induction sp generalizing n with
  | nil =>
    intro v ev
    obtain ⟨ys,build,consume⟩ := bindOK.mp ev
    match n with
    | 0 => contradiction
    | 1 => rw [nilRun] at build; contradiction
    | n+2 =>
      rw [nilRun] at build
      simp [start,evalAt,evalWith,Code.layer,pureOK] at build
      subst ys
      rw [nilRun] at consume ⊢
      exact (evalNext _).1 _ _ _ (moved base (baseFits g j u w) _ _ consume)
  | @cons t l x sp ih =>
    intro v ev
    obtain ⟨ys,build,consume⟩ := bindOK.mp ev
    match n with
    | 0 => contradiction
    | 1 => simp [run,routes,arms,dispatchAt,dispatchWith,Eval.select,Eval.applyArm,evalWith,bindOK] at build
    | n+2 =>
      rw [consRun] at build
      obtain ⟨ts,ht,hh⟩ := bindOK.mp build
      unfold push at hh
      obtain ⟨y,hy,rfl⟩ := built hh
      cases r with
      | false =>
        rw [shortRun] at consume ⊢
        exact bound (moved head (shortFits g i ts t x a t w) n _ hy)
          (moved step (firstFits g j ts y u t x w) _ _ consume)
      | true =>
        rw [consRun] at consume ⊢
        obtain ⟨q,hq,body⟩ := bindOK.mp consume
        exact bindOK.mpr ⟨q,ih _ (bindOK.mpr ⟨ts,ht,hq⟩),bound (moved head (headFits g i ts t x a q t w) n _ hy)
          (moved step (stepFits g j q ts y u t x w) _ _ body)⟩

-- All top-level functions use the older entries, in their original order.
theorem lexical {tab g} (s : Chain.Frames tab g) (i : Nat) (b : Code)
    (h : tab[i]? = some (some (.fn b))) :
    g[i]? = some (.fn (g.drop (i+1)) b) := by
  induction s generalizing i with
  | nil => simp at h
  | skip _ ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i h
  | @add tab g n c x prev ev ih =>
    cases i with
    | succ i => exact ih i h
    | zero =>
      simp at h
      subst c
      cases n with
      | zero => contradiction
      | succ =>
        simp [evalAt,evalWith,pureOK] at ev
        subst x; rfl

def loop (r : Bool) (z b : Code) := Code.elim (routes r) (arms r z b) (.slot 0)
def pipe (i j : Nat) := Code.fn (.call (.slot (j+1)) (.call (.slot (i+1)) (.slot 0)))

theorem _root_.AutoRegion.Cut.loopAt (n g ps as x) :
    evalAt (n+2) (x::g) (.elim ps as (.slot 0)) = dispatchAt (n+1) (x::g) ps as x := by
  simp only [evalAt,evalWith.eq_def strict (n+2),evalWith.eq_def strict (n+1),Code.layer,lookupSlot,List.getElem?_cons_zero,
    Option.getD_some,pure_bind]

-- Opening the two lexical frames is independent of how the fused
-- branches were obtained. Only their dispatch composition is required.
theorem pipeWith {tab g i l ps qs as bs cs x} (s : Chain.Frames tab g)
    (prod : tab[i]? = some (some (.fn (.elim ps as (.slot 0)))))
    (cons : tab[l]? = some (some (.fn (.elim qs bs (.slot 0)))))
    (compose : ∀ ys n, Cut.Composes
      (dispatchAt n (x::g.drop (i+1)) ps as)
      (dispatchAt n (ys::g.drop (l+1)) qs bs)
      (dispatchAt (n+1) (x::g) qs cs) x) (n) :
    Keeps (invoke n g [x] (pipe i l)) (invoke n g [x] (.fn (.elim qs cs (.slot 0)))) := by
  intro v ev
  match n with
  | 0 => contradiction
  | 1 | 2 | 3 => simp [pipe,Chain.enterOne,evalAt,evalWith,Code.layer,lookupSlot,Eval.binary,Eval.beta,
      bindOK,lexical s i _ prod,enter] at ev
  | n+4 =>
    rw [pipe,Chain.enterOne] at ev
    simp only [evalAt,evalWith.eq_def strict (n+4),evalWith.eq_def strict (n+3) (x::g),evalWith.eq_def strict (n+2) (x::g),
      Code.layer,lookupSlot,Eval.binary,Eval.beta,List.getElem?_cons_succ,List.getElem?_cons_zero,
      lexical s i _ prod,lexical s l _ cons,
      Option.getD_some,pure_bind,enter,bindOK] at ev
    obtain ⟨ys,build,consume⟩ := ev
    rw [← evalAt,Cut.loopAt] at build consume
    rw [Chain.enterOne,Cut.loopAt]
    exact compose ys (n+2) v (bindOK.mpr ⟨ys,(evalNext _).2 _ _ _ _ _ build,consume⟩)

theorem pipeSafe {tab g i j r z b k f d z' f' b'} (s : Chain.Frames tab g)
    (prod : tab[i]? = some (some (.fn (loop true (start k) (push k f)))))
    (cons : tab[j]? = some (some (.fn (loop r z b))))
    (base : move (baseSlots j) d z = some z')
    (head : move (mapSlots i r) d f = some f')
    (step : move (if r then foldSlots j else firstSlots j) d b = some b')
    {x} (sp : Spine x) (n) :
    Keeps (invoke n g [x] (pipe i j)) (invoke n g [x] (.fn (loop r z' (bindHead f' b')))) := by
  unfold loop at prod cons ⊢
  exact pipeWith s prod cons (fun _ _ => fuse base head step sp) n

def readMap : Code → Option (String × Code)
  | .fn (.elim [[],[false,true]] [.node k 0 [],.fn (.fn (.fn (.node l 1 [f,.slot 0])))] (.slot 0)) =>
      if k = l then some (k,f) else none
  | _ => none

def readFold : Code → Option (Bool × Code × Code)
  | .fn (.elim [[],[false,true]] [z,.fn (.fn (.fn b))] (.slot 0)) => some (true,z,b)
  | .fn (.elim [[],[false,false]] [z,.fn (.fn b)] (.slot 0)) => some (false,z,b)
  | _ => none

theorem mapOK {c k f} (h : readMap c = some (k,f)) :
    c = .fn (loop true (start k) (push k f)) := by
  unfold readMap at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp at h; obtain ⟨rfl,rfl⟩ := h; subst_vars; rfl

theorem foldOK {c r z b} (h : readFold c = some (r,z,b)) :
    c = .fn (loop r z b) := by
  unfold readFold at h
  split at h <;> try contradiction
  all_goals simp at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl

def candidate (d : Nat) (tab : Cross.Table) : Nat → Code → Option Code
  | 1,.fn (.call (.slot (j+1)) (.call (.slot (i+1)) (.slot 0))) => do
    let producer ← tab[i]?.join
    let consumer ← tab[j]?.join
    let (_,f) ← readMap producer
    let (r,z,b) ← readFold consumer
    let z' ← move (baseSlots j) d z
    let f' ← move (mapSlots i r) d f
    let b' ← move (if r then foldSlots j else firstSlots j) d b
    return .fn (loop r z' (bindHead f' b'))
  | _,_ => none

theorem candidateSafe {tab g d c out} (s : Chain.Frames tab g)
    (p : candidate d tab 1 c = some out) {x} (sp : Spine x) (n) :
    Keeps (invoke n g [x] c) (invoke n g [x] out) := by
  unfold candidate at p
  split at p <;> try contradiction
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at p
  obtain ⟨a,ha,b,hb,⟨k,f⟩,m,⟨r,z,u⟩,q,z',base,f',head,b',step,rfl⟩ := p
  rw [mapOK m] at ha
  rw [foldOK q] at hb
  exact pipeSafe s (Option.join_eq_some_iff.mp ha) (Option.join_eq_some_iff.mp hb) base head step sp n

def prepare (d t : Nat) (tab : Cross.Table) (arity : Nat) (c : Code) : Code :=
  (candidate t tab arity c).getD (Chain.prepare d t tab arity c)

-- Spine is required only when we actually replace a recursive pipeline.
-- Machine.Value itself also admits malformed tags and truncated rows.
def Input (t : Nat) (tab : Cross.Table) (xs : List Value) (c : Code) :=
  ∀ out, candidate t tab xs.length c = some out → ∃ x, xs = [x] ∧ Spine x

theorem prepare_safe {tab g t xs c} (lk : Chain.Frames tab g) (ok : Input t tab xs c)
    (d n v) (ev : invoke n g xs c = .ok v) :
    ∃ m, invoke m g xs (prepare d t tab xs.length c) = .ok v := by
  unfold prepare
  cases p : candidate t tab xs.length c with
  | none => exact Chain.prepare_safe lk d t n xs c v ev
  | some out =>
    obtain ⟨x,rfl,sp⟩ := ok out p
    exact ⟨n,candidateSafe lk p sp n v ev⟩

theorem agree {tab g t xs c} (lk : Chain.Frames tab g) (ok : Input t tab xs c)
    (d n m) :
    Agree (invoke n g xs c) (invoke m g xs (prepare d t tab xs.length c)) :=
  invokeAgree m (prepare_safe lk ok d n)

#print axioms fuse
#print axioms candidateSafe
#print axioms prepare_safe
#print axioms agree
end AutoRegion.Deforest
