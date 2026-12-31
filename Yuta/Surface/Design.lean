import Yuta.Surface.Minimal

/-! Finite property boundaries. The dependency graph suggests which declarations
to vary. Each resulting program is checked again, including edits that retain
an old body whose callees changed. No new rule for accepting a cache hit. -/
namespace Surface.Recheck.Design
open Minimal

/-- New parameters occupy an initial block. Old locals move out of it.
Only fully resolved names selected for abstraction enter that block. -/
def introduce (slots : List Name) (x : Name) : Name :=
  match x with
  | .bound i => .bound (slots.length + i)
  | _ => if slots.contains x then .bound (slots.idxOf x) else x

def restore (slots : List Name) : Name → Name
  | .bound i => slots[i]?.getD (.bound (i - slots.length))
  | x => x

theorem restore_introduce (slots : List Name) (x : Name) :
    restore slots (introduce slots x) = x := by
  have slot (y : Name) (h : y ∈ slots) : restore slots (.bound (slots.idxOf y)) = y := by
    have lt := List.idxOf_lt_length_iff.mpr h
    simp [restore, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  cases x with
  | bound i => simp [introduce,restore]
  | decl ks s =>
    by_cases h : Name.decl ks s ∈ slots
    · simpa [introduce,h] using slot _ h
    · simp [introduce,h,restore]
  | ctor ks s =>
    by_cases h : Name.ctor ks s ∈ slots
    · simpa [introduce,h] using slot _ h
    · simp [introduce,h,restore]

theorem introduce_injective (slots : List Name) {x y : Name}
    (h : introduce slots x = introduce slots y) : x = y := by
  simpa only [restore_introduce] using congrArg (restore slots) h

/- A total renaming, also under patterns, types and dependent binders.
The general effectful Syn.walk is partial, so its equations cannot be used
to prove this structural round trip in the kernel. -/
section
variable (f : Name → Name)
mutual
private def pat : Pat Name → Pat Name
  | .wild p => .wild p
  | .var p x => .var p (f x)
  | .ctor p c xs => .ctor p (f c) (pats xs)
  | .tuple p x y => .tuple p (pat x) (pat y)
private def pats : List (Pat Name) → List (Pat Name)
  | [] => []
  | x::xs => pat x :: pats xs
end

mutual
def rename : Syn Name → Syn Name
  | .known t => .known t
  | .name p x ts => .name p (f x) (terms ts)
  | .call p g xs => .call p (rename g) (terms xs)
  | .same p x y => .same p (rename x) (rename y)
  | .arrow p o ps t => .arrow p o (params ps) (rename t)
  | .tuple p a b => .tuple p (param a) (rename b)
  | .lam p ps b => .lam p (params ps) (rename b)
  | .cases p x e bs => .cases p (rename x) (f e) (arms bs)
  | .bind p m r t x b => .bind p m (pat f r) (opt t) (rename x) (rename b)
  | .rewrite p k x b => .rewrite p k (rename x) (rename b)
  | .hole p x => .hole p x
private def param : Param Name → Param Name
  | .mk p m x t => .mk p m (f x) (opt t)
private def opt : Option (Syn Name) → Option (Syn Name)
  | none => none
  | some x => some (rename x)
private def terms : List (Syn Name) → List (Syn Name)
  | [] => []
  | x::xs => rename x :: terms xs
private def params : List (Param Name) → List (Param Name)
  | [] => []
  | x::xs => param x :: params xs
private def arm : Pat Name × Syn Name → Pat Name × Syn Name
  | (r,x) => (pat f r,rename x)
private def arms : List (Pat Name × Syn Name) → List (Pat Name × Syn Name)
  | [] => []
  | x::xs => arm x :: arms xs
end
end

private theorem restore_pat (ks : List Name) (p : Pat Name) :
    pat (restore ks) (pat (introduce ks) p) = p := by
  induction p using Pat.rec (motive_2 := fun ps => pats (restore ks) (pats (introduce ks) ps) = ps)
    <;> simp_all [pat,pats,restore_introduce]

theorem restore_body (ks : List Name) (x : Syn Name) :
    rename (restore ks) (rename (introduce ks) x) = x := by
  apply Syn.rec (motive_1 := fun a => rename (restore ks) (rename (introduce ks) a) = a)
    (motive_2 := fun a => param (restore ks) (param (introduce ks) a) = a)
    (motive_3 := fun a => terms (restore ks) (terms (introduce ks) a) = a)
    (motive_4 := fun a => params (restore ks) (params (introduce ks) a) = a)
    (motive_5 := fun a => arms (restore ks) (arms (introduce ks) a) = a)
    (motive_6 := fun a => opt (restore ks) (opt (introduce ks) a) = a)
    (motive_7 := fun a => arm (restore ks) (arm (introduce ks) a) = a)
    (t := x) <;> intros <;> simp_all [rename,param,terms,params,arms,opt,arm,restore_introduce,restore_pat]

structure Axis where
  ty : String
  vals : List String
  deriving Inhabited

def axis (w : World) (t : Yuta.Term.Expr) : Err Axis := do
  let .fam k [] := t | throw "expected an enumeration"
  let some i := w.instOf k [] | throw "unknown type"
  let some (_,d,_) := w.types.find? (fun e => e.1 == i.ref.key) | throw "missing declaration"
  let some cs := d.ctors | throw "opaque input"
  unless d.info && d.tparams.isEmpty && d.indices.isEmpty && !cs.isEmpty &&
      cs.all (·.fields.isEmpty) do throw "expected a nonempty data enumeration"
  return ⟨i.ref.key,cs.map (·.name)⟩

def inputs (w : World) (keys : List String) : Err (List (String × Axis)) :=
  keys.mapM fun k => do
    let some e := w.fns.lookup k | throw s!"unknown replacement {k}"
    let .done f := e.state | throw s!"unchecked replacement {k}"
    unless f.key == k && !f.law && f.names.isEmpty && e.tps.isEmpty && e.decl.body.isSome do
      throw s!"expected a closed operation at {k}"
    return (k,← axis w f.ty)

/-- None keeps the body, not its old value. -/
abbrev Edit := List (String × Option String)

def edits : List (String × Axis) → List Edit
  | [] => [[]]
  | (k,d)::ds =>
    let rest := edits ds
    (none :: d.vals.map some).flatMap fun v => rest.map ((k,v) :: ·)

inductive Fits : List (String × Axis) → Edit → Prop
  | nil : Fits [] []
  | cons {v : Option String} {k d ds xs} :
    (v = none ∨ ∃ x ∈ d.vals, v = some x) → Fits ds xs → Fits ((k,d)::ds) ((k,v)::xs)

theorem edits_iff (ds : List (String × Axis)) (xs : Edit) :
    xs ∈ edits ds ↔ Fits ds xs := by
  constructor
  · induction ds generalizing xs with
    | nil => simp [edits]; rintro rfl; exact .nil
    | cons p ds ih =>
      obtain ⟨k,d⟩ := p
      intro h
      obtain ⟨v,hv,hys⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hys
      exact .cons (by simpa [eq_comm] using hv) (ih _ hy)
  · intro h
    induction h with
    | nil => simp [edits]
    | @cons v k d ds ys hv _ ih =>
      exact List.mem_flatMap.mpr ⟨v,by simpa [eq_comm] using hv,List.mem_map.mpr ⟨ys,ih,rfl⟩⟩

def substitute (ms : List Spec) (xs : Edit) : List Spec :=
  ms.map fun m => {m with items := m.items.map fun
    | .fn f => match xs.lookup (m.name ++ "." ++ f.name) with
      | some (some x) => .fn {f with body := some (.name f.pos x [])}
      | _ => .fn f
    | i => i}

private def readBack (place : Place) (d : Resolved) :
    Err {i : Item // (i.resolve place).item.same d.item = true} :=
  let i := d.apart.write place
  if h : (i.resolve place).item.same d.item then .ok ⟨i,h⟩
  else .error "abstraction would change a binding"

/-- Lift the resolved operation, checking binder numbering after printing.
An indirect dependency is not rewritten by this pass. The validator below
rejects a lift if such a dependency can distinguish an edit. -/
def lift {old ms} (a : Session old ms) (key : String) (ds : List (String × Axis)) :
    Err (List Spec) := do
  let some ⟨.fn f,shown⟩ := a.graph.source.lookup key | throw "unknown observation"
  unless !f.law && f.params.isEmpty && f.tparams.isEmpty && f.out.isSome do
    throw "expected a closed observation with an explicit result type"
  let some term := f.body | throw "open observation"
  let slots := ds.map fun (k,_) => Name.decl [k] (lastName k)
  let args := ds.zipIdx.map fun ((_,d),i) =>
    Param.mk {} none (Name.bound i) (some (.name {} (.decl [d.ty] (lastName d.ty)) []))
  let body := rename (introduce slots) term
  let d : Resolved := ⟨.fn {f with name := "observe",params := args,body := some body},
    ((List.range slots.length).map (fun i => "arg" ++ toString i)).toArray ++ shown⟩
  if ms.any (·.name == "Lifted") then throw "Lifted already in use"
  let m : Spec := {name := "Lifted",pos := {},items := (interface ms).map fun t => .use {} t.name}
  let item ← readBack (Place.at (ms ++ [m]) m) d
  return ms ++ [{m with items := m.items ++ [item.val]}]

/-- A property of a replacement may be equality of a resolved declaration
or equality of the printed answer at a specified call. Both can be goals. -/
structure Request where
  pool : List Premise
  goals : List Premise

structure Sample where
  edit : Edit
  agreed : List Premise

def Sample.holds (s : Sample) (p : Premise) := s.agreed.contains p

def Sample.passes (q : Request) (s : Sample) := q.goals.all s.holds

def boundaries (q : Request) (ss : List Sample) :=
  supports ss q.pool.eraseDups Sample.holds (Sample.passes q)

theorem boundaries_iff (q : Request) (ss : List Sample) (ps : List Premise) :
    ps ∈ boundaries q ss ↔ MinimalFor q.pool.eraseDups
      (Sufficient (· ∈ ss) (fun s p => p ∈ s.agreed)
        (fun s => ∀ p ∈ q.goals, p ∈ s.agreed)) ps := by
  unfold boundaries
  rw [supports_iff]
  simp [Sample.passes, Sample.holds]

def witness (q : Request) (ss : List Sample) (ps : List Premise) (p : Premise) :=
  ss.find? fun s => !s.passes q && ps.all fun x => x == p || s.holds x

theorem witness_exists {q : Request} {ss : List Sample} {ps : List Premise}
    (h : ps ∈ boundaries q ss) {p : Premise} (hp : p ∈ ps) :
    (witness q ss ps p).isSome = true := by
  obtain ⟨s,hs,bad,rest⟩ := necessary h p hp
  simp only [witness,List.find?_isSome,Bool.and_eq_true,List.all_eq_true]
  refine ⟨s,hs,by simpa using bad,?_⟩
  intro x hx
  by_cases e : x = p
  · simp [e]
  · simp [rest x hx e]

/-- A lifted program is an independently checked program, not a promise
that textual replacement worked. -/
structure Projection where
  key : String
  modules : List Spec
  checked : CheckedWorld (reconnect []) modules

def Projection.run (p : Projection) (args : List String) :=
  p.checked.run "Lifted.observe" args

def arguments {old ms} (a : Session old ms) (xs : Edit) :=
  xs.mapM fun (k,_) => a.checked.run k []

def Faithful {old ms} (b : Session old ms) (xs : Edit) (p : Projection) :=
  ∃ args out, arguments b xs = .ok args ∧
    b.checked.run p.key [] = .ok out ∧ p.run args = .ok out

private def validate {old ms} (b : Session old ms) (xs : Edit) (p : Projection) :
    Err {_u : Unit // Faithful b xs p} := do
  match h : arguments b xs with
  | .error msg => throw msg
  | .ok args =>
    match e : b.checked.run p.key [], f : p.run args with
    | .ok x, .ok y =>
      if eq : x = y then return ⟨(),args,x,h,e,eq.symm ▸ f⟩
      else throw s!"abstraction changes {p.key} at {repr xs}: {x} versus {y}"
    | .error msg, _ | _, .error msg => throw msg

variable {old : History} {ms : List Spec}

def Valid (a : Session old ms) (q : Request) (p : Option Projection) (s : Sample) :=
  ∃ b : Session a.history (substitute ms s.edit),
    verify a.history (substitute ms s.edit) = .ok b ∧
    (∀ x ∈ q.pool ++ q.goals, x ∈ s.agreed ↔ agrees a b x = .ok true) ∧
    ∀ z, p = some z → Faithful b s.edit z

private def checked (history : History) (ns : List Spec) :
    Err {b : Session history ns // verify history ns = .ok b} :=
  match verify history ns with
  | .ok b => .ok ⟨b,rfl⟩
  | .error msg => .error msg

private def sample (a : Session old ms) (q : Request) (p : Option Projection)
    (xs : Edit) : Err {s : Sample // s.edit = xs ∧ Valid a q p s} := do
  let ⟨b,fresh⟩ ← checked a.history (substitute ms xs)
  discard (a.change b (xs.map Prod.fst) [])
  for (k,v) in xs do
    if let some value := v then
      unless (← b.checked.run k []) == value do throw s!"misbound constructor at {k}"
  match h : Minimal.compare a b 0 (q.pool ++ q.goals) [] with
  | .error msg => throw msg
  | .ok r =>
    have sound : ∀ x ∈ q.pool ++ q.goals, x ∈ r.agreed ↔ agrees a b x = .ok true := by
      intro x hx
      exact (compare_sound h).1 x |>.trans (and_iff_right hx)
    match hp : p with
    | none => return ⟨⟨xs,r.agreed⟩,rfl,b,fresh,sound,by simp [hp]⟩
    | some z =>
      let proof ← validate b xs z
      return ⟨⟨xs,r.agreed⟩,rfl,b,fresh,sound,by intro y e; have hzy := Option.some.inj (hp.symm.trans e); subst y; exact proof.property⟩

private def collect (a : Session old ms) (q : Request) (p : Option Projection)
    (xs : List Edit) : Err {ss : List Sample // ss.map Sample.edit = xs ∧ ∀ s ∈ ss, Valid a q p s} :=
  match xs with
  | [] => .ok ⟨[],by simp⟩
  | x::rest => do
    let ⟨s,eq,h⟩ ← sample a q p x
    let ⟨ss,tail,valid⟩ ← collect a q p rest
    return ⟨s::ss,by simp [eq,tail],by simpa only [List.forall_mem_cons] using And.intro h valid⟩

structure Study (a : Session old ms) (q : Request) where
  axes : List (String × Axis)
  projection : Option Projection
  generated : ∀ p, projection = some p → lift a p.key axes = .ok p.modules
  samples : List Sample
  complete : samples.map Sample.edit = edits axes
  valid : ∀ s ∈ samples, Valid a q projection s

/-- Soundness of successful translation validation on the entire finite
substitution domain, not just on the original observation. -/
theorem Study.faithful {a : Session old ms} {q} (d : Study a q) {p}
    (used : d.projection = some p) {xs} (fits : Fits d.axes xs) :
    ∃ b : Session a.history (substitute ms xs),
      verify a.history (substitute ms xs) = .ok b ∧
      Approved (reconnect []) (substitute ms xs) b.restore ∧ Faithful b xs p := by
  have h := (edits_iff ..).mpr fits
  rw [← d.complete] at h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,eq,_,good⟩ := d.valid s hs
  exact ⟨b,eq,b.cold,good p used⟩

/-- Implication quantified over actual approved substitutions. -/
def Preserves (a : Session old ms) (axes : List (String × Axis)) (q : Request)
    (ps : List Premise) :=
  ∀ xs, Fits axes xs → ∀ b, verify a.history (substitute ms xs) = .ok b →
    (∀ p ∈ ps, agrees a b p = .ok true) → ∀ p ∈ q.goals, agrees a b p = .ok true

variable {a : Session old ms} {q : Request}

theorem Study.sufficient_iff (d : Study a q) (ps : List Premise) (sub : ps ⊆ q.pool) :
    Sufficient (· ∈ d.samples) (fun s p => p ∈ s.agreed)
        (fun s => ∀ p ∈ q.goals, p ∈ s.agreed) ps ↔ Preserves a d.axes q ps := by
  constructor
  · intro sufficient xs fits b ok pass
    have h := (edits_iff ..).mpr fits
    rw [← d.complete] at h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨c,eq,valid,_⟩ := d.valid s hs
    cases Except.ok.inj (eq.symm.trans ok)
    have all := sufficient s hs (fun p hp =>
      (valid p (List.mem_append_left _ (sub hp))).mpr (pass p hp))
    exact fun p hp => (valid p (List.mem_append_right _ hp)).mp (all p hp)
  · intro sufficient s hs pass
    have mem : s.edit ∈ edits d.axes := d.complete ▸ List.mem_map_of_mem hs
    obtain ⟨b,eq,valid,_⟩ := d.valid s hs
    have all := sufficient _ ((edits_iff ..).mp mem) b eq (fun p hp =>
      (valid p (List.mem_append_left _ (sub hp))).mp (pass p hp))
    exact fun p hp => (valid p (List.mem_append_right _ hp)).mpr (all p hp)

theorem Study.minimal_iff (d : Study a q) (ps : List Premise) :
    ps ∈ boundaries q d.samples ↔ MinimalFor q.pool.eraseDups (Preserves a d.axes q) ps := by
  rw [boundaries_iff]
  unfold MinimalFor
  apply and_congr_right
  intro sub
  have inc : ps ⊆ q.pool := fun _ h => List.mem_eraseDups.mp (sub.subset h)
  rw [d.sufficient_iff ps inc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ys
  apply forall_congr'
  intro smaller
  rw [d.sufficient_iff ys (fun _ h => inc (smaller.subset h))]

/-- Each retained property is justified by an actual substitution that
survives checking, meets every other premise, and breaks the goal. -/
theorem Study.necessary (d : Study a q) {ps} (h : ps ∈ boundaries q d.samples)
    {p} (hp : p ∈ ps) :
    ∃ xs, Fits d.axes xs ∧ ∃ b : Session a.history (substitute ms xs),
      verify a.history (substitute ms xs) = .ok b ∧
      (∀ x ∈ ps, x ≠ p → agrees a b x = .ok true) ∧
      ¬(∀ x ∈ q.goals, agrees a b x = .ok true) := by
  obtain ⟨s,hs,bad,rest⟩ := Minimal.necessary h p hp
  obtain ⟨b,eq,valid,_⟩ := d.valid s hs
  have mem : s.edit ∈ edits d.axes := d.complete ▸ List.mem_map_of_mem hs
  refine ⟨s.edit,(edits_iff ..).mp mem,b,eq,?_,?_⟩
  · intro x hx ne
    have inc := List.mem_eraseDups.mp (((d.minimal_iff ps).mp h).1.subset hx)
    exact (valid x (List.mem_append_left _ inc)).mp (List.contains_iff_mem.mp (rest x hx ne))
  · intro ok
    exact bad (List.all_eq_true.mpr fun x hx =>
      List.contains_iff_mem.mpr ((valid x (List.mem_append_right _ hx)).mpr (ok x hx)))

private def project (a : Session old ms) (ds : List (String × Axis)) (observe : Option String) :
    Err {p : Option Projection // ∀ z, p = some z → lift a z.key ds = .ok z.modules} := do
  let some k := observe | return ⟨none,by simp⟩
  if (ds.map Prod.fst).contains k then throw "cannot abstract the observation itself"
  match h : lift a k ds with
  | .error msg => throw msg
  | .ok lifted =>
    let z ← ordinary lifted
    return ⟨some ⟨k,lifted,z.checked⟩,by intro v eq; cases eq; exact h⟩

def study (a : Session old ms) (keys : List String) (q : Request)
    (observe : Option String := none) : Err (Study a q) := do
  let ds ← inputs a.world keys.eraseDups
  let ⟨p,generated⟩ ← project a ds observe
  let ⟨ss,complete,valid⟩ ← collect a q p (edits ds)
  return ⟨ds,p,generated,ss,complete,valid⟩

def dependencies (a : Session old ms) (key : String) :=
  let b := a.graph
  (b.retain [key]).filter fun k => k != key &&
    (b.source.lookup k).any fun r => r.item matches
      .fn {law := false,params := [],tparams := [],body := some _,..}

def infer (a : Session old ms) (key : String) : Err ((q : Request) × Study a q) := do
  let keys := dependencies a key
  let pool := keys.flatMap fun k => [Premise.definition k, .answer ⟨k,[]⟩]
  let q : Request := ⟨pool,[.answer ⟨key,[]⟩]⟩
  return ⟨q,← study a keys q (some key)⟩

end Surface.Recheck.Design
