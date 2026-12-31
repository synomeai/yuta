import Init
/-! Experiments with occupancy, value observations, independent cells,
and reference generations. Only safety and the explicitly chosen outputs
are observed. Faults are absorbing. Finite tables are specification
witnesses, not a proposed runtime representation. -/
namespace MemoryObservation
structure Machine (S I O : Type) where
  start : S
  step : S → I → S
  obs : S → O

namespace Machine
variable {S I O : Type} (M : Machine S I O)
def run (w : List I) (s : S) := w.foldl M.step s
def atEnd (w : List I) := M.run w M.start
def view (w : List I) := M.obs (M.atEnd w)
def Future (u v : List I) := ∀ k, M.view (u++k) = M.view (v++k)
def Ctx (u v : List I) := ∀ p, M.Future (p++u) (p++v)
def Sep := ∀ x y, (∀ k, M.obs (M.run k x) = M.obs (M.run k y)) → x = y
def Onto := ∀ x, ∃ w, M.atEnd w = x
theorem append (u v : List I) (s : S) :
    M.run (u++v) s = M.run v (M.run u s) := List.foldl_append
theorem right (h : M.Sep) (u v : List I) :
    M.Future u v ↔ M.atEnd u = M.atEnd v := by
  simp only [Future,view,atEnd,M.append]
  exact ⟨h _ _,fun e k => by rw [e]⟩
theorem both (h : M.Sep) (r : M.Onto) (u v : List I) :
    M.Ctx u v ↔ M.run u = M.run v := by
  simp only [Ctx,M.right h,atEnd,M.append]
  constructor
  · intro e; funext s
    obtain ⟨p,rfl⟩ := r s
    exact e p
  · intro e p; rw [e]
theorem refine {B : Type} (g : O → B) (u v : List I) (h : M.Ctx u v) :
    ({M with obs := g ∘ M.obs} : Machine S I B).Ctx u v := by
  exact fun p k => congrArg g (h p k)
end Machine

def Enough {I S : Type} (R : List I → List I → Prop) (f : List I → S) :=
  ∀ u v, f u = f v → R u v

theorem lower {I : Type} {R : List I → List I → Prop}
    (ws : List (List I)) (apart : ws.Pairwise (fun a b => ¬ R a b))
    {n : Nat} {code : List I → Fin n} (safe : Enough R code) : ws.length ≤ n := by
  have h : (ws.map code).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact apart.imp (fun {x y} k e => k (safe x y e))
  simpa using h.length_le_of_subset (l₂:=List.finRange n) (fun x _ => List.mem_finRange x)

inductive Op where
 | alloc (v : Bool) | read | write (v : Bool) | free
 deriving DecidableEq
open Op
def safe : Machine (Option Bool) Op Bool where
 start := some false
 obs := Option.isSome
 step
  | some false, .alloc _ => some true
  | some true, .read | some true, .write _ => some true
  | some true, .free => some false
  | _, _ => none
theorem sep : safe.Sep := by
  intro x y h
  have a := h []
  have b := h [read]
  match x,y with
  | none,none | some false,some false | some true,some true => rfl
  | none,some _ | some _,none | some false,some true | some true,some false => contradiction
theorem onto : safe.Onto := by
  rintro (_|(_|_))
  · exact ⟨[free],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[alloc false],rfl⟩

def rich : Machine (Option (Option Bool)) Op (Option (Option Bool)) where
 start := some none
 obs := id
 step
  | some none, .alloc v => some (some v)
  | some (some v), .read => some (some v)
  | some (some _), .write v => some (some v)
  | some (some _), .free => some none
  | _,_ => none
theorem richSep : rich.Sep := fun _ _ h => h []
theorem richOnto : rich.Onto := by
  rintro (_|(_|v))
  · exact ⟨[free],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[alloc v],rfl⟩

def ops := [alloc false,alloc true,read,write false,write true,free]
theorem present (op : Op) : op ∈ ops := by
  cases op with
  | alloc v | write v => cases v <;> decide
  | _ => decide

namespace Machine
variable {S O : Type} (M : Machine S Op O)
def table (inputs : List S) (w : List Op) := inputs.map (M.run w)
theorem tableEq (inputs : List S) (all : ∀ x, x ∈ inputs) (u v : List Op) :
    M.table inputs u = M.table inputs v ↔ M.run u = M.run v := by
  unfold table
  rw [List.map_inj_left]
  exact ⟨fun h => funext (fun a => h a (all a)),fun h _ _ => by rw [h]⟩

theorem cover (inputs : List S) (reps : List (List Op))
    (init : inputs ∈ reps.map (M.table inputs))
    (closed : ∀ t ∈ reps.map (M.table inputs), ∀ op ∈ ops,
      t.map (fun s => M.step s op) ∈ reps.map (M.table inputs)) (w : List Op) :
    M.table inputs w ∈ reps.map (M.table inputs) := by
  have aux (v u : List Op) (ok : M.table inputs u ∈ reps.map (M.table inputs)) :
      M.table inputs (u++v) ∈ reps.map (M.table inputs) := by
    induction v generalizing u with
    | nil => simpa using ok
    | cons o v ih =>
      rw [← List.singleton_append,← List.append_assoc]
      apply ih
      have h := closed _ ok o (present o)
      have eq : M.table inputs (u++[o]) = (M.table inputs u).map (fun s => M.step s o) := by
        unfold table
        rw [List.map_map]
        apply congrArg (fun f => inputs.map f)
        funext x; rw [M.append]; rfl
      rw [eq]; exact h
  exact aux w [] (by change inputs.map id ∈ _; simpa using init)

theorem minimal (inputs : List S) (all : ∀ x, x ∈ inputs)
    (reps : List (List Op)) (nd : (reps.map (M.table inputs)).Nodup)
    (s : M.Sep) (r : M.Onto)
    {n : Nat} {code : List Op → Fin n} (h : Enough M.Ctx code) : reps.length ≤ n := by
  apply lower reps _ h
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd
  exact nd.imp (fun {a b} ne e => ne ((M.tableEq inputs all a b).mpr ((M.both s r a b).mp e)))
end Machine

def si : List (Option Bool) := [none,some false,some true]
def ri : List (Option (Option Bool)) := [none,some none,some (some false),some (some true)]
def six := [[],[alloc false],[free],[read],[alloc false,free],[free,free]]
def nine := six ++ [[alloc true],[write false],[write true]]
theorem sixCover (w : List Op) : safe.table si w ∈ six.map (safe.table si) :=
  safe.cover si six (by decide) (by decide) w
theorem nineCover (w : List Op) : rich.table ri w ∈ nine.map (rich.table ri) :=
  rich.cover ri nine (by decide) (by decide) w
theorem sixMin {n : Nat} {code : List Op → Fin n} (h : Enough safe.Ctx code) : 6 ≤ n :=
  safe.minimal si (by rintro (_|(_|_)) <;> decide) six (by decide) sep onto h
theorem nineMin {n : Nat} {code : List Op → Fin n} (h : Enough rich.Ctx code) : 9 ≤ n :=
  rich.minimal ri (by rintro (_|(_|(_|_))) <;> decide) nine (by decide) richSep richOnto h

theorem threeMin {n : Nat} {code : List Op → Fin n} (h : Enough safe.Future code) : 3 ≤ n := by
  apply lower [[],[alloc false],[free]] _ h
  simp only [safe.right sep]
  decide
theorem fourMin {n : Nat} {code : List Op → Fin n} (h : Enough rich.Future code) : 4 ≤ n := by
  apply lower [[],[alloc false],[alloc true],[free]] _ h
  simp only [rich.right richSep]
  decide

theorem separate :
    safe.Future [] [alloc false,free] ∧ ¬ safe.Ctx [] [alloc false,free] := by
  refine ⟨(safe.right sep ..).mpr rfl,?_⟩
  intro h
  have e := congrFun ((safe.both sep onto ..).mp h) (some true)
  cases e

theorem order :
    safe.Ctx [write false,write true] [write true,write false] ∧
    ¬ rich.Ctx [write false,write true] [write true,write false] := by
  constructor
  · apply (safe.both sep onto ..).mpr
    funext s; match s with
    | none | some false | some true => rfl
  · intro h
    have e := congrFun ((rich.both richSep richOnto ..).mp h) (some (some true))
    cases e

theorem overwritten (v w : Bool) :
    rich.Ctx [write v,write w] [write w] := by
  apply (rich.both richSep richOnto ..).mpr
  funext s
  match s with
  | none | some none | some (some _) => rfl

theorem repeatedRead :
    rich.Ctx [read,read] [read] ∧ ¬ rich.Ctx [read] [] := by
  constructor
  · apply (rich.both richSep richOnto ..).mpr
    funext s; match s with
    | none | some none | some (some _) => rfl
  · intro h
    have e := congrFun ((rich.both richSep richOnto ..).mp h) (some none)
    cases e

def project : Option (Option Bool) → Option Bool := Option.map Option.isSome
theorem simulation (w : List Op) (s) :
    project (rich.run w s) = safe.run w (project s) := by
  have atom (x : Option (Option Bool)) (o : Op) :
      project (rich.step x o) = safe.step (project x) o := by
    match x with
    | none | some none | some (some _) => cases o <;> rfl
  induction w generalizing s with
  | nil => rfl
  | cons o w ih =>
    change project (rich.run w (rich.step s o)) = safe.run w (safe.step (project s) o)
    rw [ih,atom]

theorem forget (u v) (h : rich.Ctx u v) : safe.Ctx u v := by
  apply (safe.both sep onto ..).mpr
  funext x
  have p : ∃ s, project s = x := by
    match x with
    | none => exact ⟨none,rfl⟩
    | some false => exact ⟨some none,rfl⟩
    | some true => exact ⟨some (some false),rfl⟩
  obtain ⟨s,rfl⟩ := p
  rw [← simulation,← simulation,(rich.both richSep richOnto ..).mp h]

def logReads : Machine (Option (Option Bool) × List Bool) Op
    (Option (Option Bool) × List Bool) where
  start := (some none,[])
  obs := id
  step s o := (rich.step s.1 o,match s.1, o with
    | some (some v), .read => v::s.2
    | _,_ => s.2)

def report (n : Nat) := alloc true :: List.replicate n read
theorem reads (n : Nat) (xs : List Bool) :
    (logReads.run (List.replicate n read) (some (some true),xs)).2.length = n + xs.length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rw [List.replicate_succ]
    change (logReads.run (List.replicate n read) (some (some true),true::xs)).2.length = _
    rw [ih,List.length_cons]; omega

theorem noBound {B : Type} (f : List Op → B) (h : Enough logReads.Future f) :
    Function.Injective (fun n => f (report n)) := by
  intro i j e
  have k := h _ _ e []
  simp only [List.append_nil] at k
  have w := congrArg (fun s => s.2.length) k
  change (logReads.run (List.replicate i read) (some (some true),[])).2.length =
    (logReads.run (List.replicate j read) (some (some true),[])).2.length at w
  simpa only [reads,List.length_nil,Nat.add_zero] using w

theorem logBreak : ¬ logReads.Ctx [read,read] [read] := by
  intro h
  have e := h [alloc true] []
  cases e


section Many
variable {I : Type} [DecidableEq I]
abbrev Mem (I : Type) := I → Bool
abbrev Prog (I : Type) := List (I × Op)
def localOps (i : I) : Prog I → List Op
 | [] => []
 | (j,o)::w => if i = j then o :: localOps i w else localOps i w

def atCell (w : Prog I) (i : I) (b : Bool) := safe.run (localOps i w) (some b)
def runMany : Prog I → Mem I → Option (Mem I)
 | [],s => some s
 | (i,o)::w,s => match safe.step (some (s i)) o with
    | none => none
    | some b => runMany w (fun j => if j = i then b else s j)

theorem stuck (w : List Op) : safe.run w none = none := by
  induction w with
  | nil => rfl
  | cons o w ih => exact ih

theorem factor (w : Prog I) (s t : Mem I) :
    runMany w s = some t ↔ ∀ i, atCell w i (s i) = some (t i) := by
  induction w generalizing s with
  | nil =>
    change some s = some t ↔ ∀ i, some (s i) = some (t i)
    simp [funext_iff]
  | cons p w ih =>
    obtain ⟨j,o⟩ := p
    rw [runMany]
    cases e : safe.step (some (s j)) o with
    | none =>
      simp only [reduceCtorEq,false_iff]
      intro h
      have k := h j
      simp only [atCell,localOps,ite_true] at k
      change safe.run (localOps j w) (safe.step (some (s j)) o) = _ at k
      rw [e,stuck] at k
      contradiction
    | some b =>
      rw [ih]
      apply forall_congr'
      intro i
      by_cases x : i = j
      · subst i
        simp only [atCell,localOps,ite_true]
        change _ ↔ safe.run (localOps j w) (safe.step (some (s j)) o) = _
        rw [e]
      · simp [atCell,localOps,x]

theorem exch {i j : I} (h : i ≠ j) (a b : Op) :
    runMany [(i,a),(j,b)] = runMany [(j,b),(i,a)] := by
  funext s
  have same (t : Mem I) :
      runMany [(i,a),(j,b)] s = some t ↔ runMany [(j,b),(i,a)] s = some t := by
    rw [factor,factor]
    apply forall_congr'
    intro k
    by_cases e : k = i
    · subst k; simp [atCell,localOps,h]
    · simp [atCell,localOps,e]
  generalize runMany [(i,a),(j,b)] s = x at *
  generalize runMany [(j,b),(i,a)] s = y at *
  cases x <;> cases y <;> simp_all

def Dead (w : Prog I) := ∀ s, runMany w s = none

theorem shadow {u v : Prog I} (h : runMany u = runMany v)
    {s t : Mem I} (ok : runMany u s = some t) (i : I) (b z : Bool)
    (e : atCell u i b = some z) : atCell v i b = some z := by
  let x : Mem I := fun j => if j = i then b else s j
  let y : Mem I := fun j => if j = i then z else t j
  have p : runMany u x = some y := by
    apply (factor ..).mpr
    intro j
    by_cases r : j = i
    · subst j; simpa [x,y] using e
    · simpa [x,y,r] using (factor ..).mp ok j
  rw [h] at p
  simpa [x,y] using (factor ..).mp p i

theorem eqSome {X : Type} {a b : Option X} (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a <;> cases b <;> simp_all

theorem exactProduct (u v : Prog I) :
    runMany u = runMany v ↔ (Dead u ∧ Dead v) ∨ atCell u = atCell v := by
  constructor
  · intro h
    by_cases z : Dead u
    · exact .inl ⟨z,fun s => by rw [← h,z]⟩
    right
    unfold Dead at z
    obtain ⟨s,p⟩ := Classical.not_forall.mp z
    cases e : runMany u s with
    | none => contradiction
    | some t =>
      have k := e
      rw [h] at k
      funext i b
      exact eqSome fun x => ⟨shadow h e i b x,shadow h.symm k i b x⟩
  · rintro (⟨a,b⟩|e)
    · exact funext fun s => (a s).trans (b s).symm
    · funext s
      apply eqSome; intro x; rw [factor,factor,e]

theorem dead_iff (w : Prog I) :
    Dead w ↔ ∃ i, ∀ b, atCell w i b = none := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have ok (i : I) : ∃ p : Bool × Bool, atCell w i p.1 = some p.2 := by
      obtain ⟨b,k⟩ := Classical.not_forall.mp (fun y => bad ⟨i,y⟩)
      cases e : atCell w i b with
      | none => contradiction
      | some c => exact ⟨(b,c),e⟩
    let p i := Classical.choose (ok i)
    have g : runMany w (fun i => (p i).1) = some (fun i => (p i).2) :=
      (factor ..).mpr fun i => Classical.choose_spec (ok i)
    rw [h] at g; contradiction
  · rintro ⟨i,k⟩ s
    cases e : runMany w s with
    | none => rfl
    | some t =>
      have := (factor ..).mp e i
      rw [k] at this; contradiction

theorem projAppend (u v : Prog I) (i : I) :
    localOps i (u ++ v) = localOps i u ++ localOps i v := by
  induction u with
  | nil => rfl
  | cons p u h => cases p; simp [localOps,h]; split <;> simp

def shard (i : I) (w : List Op) := w.map (fun o => (i,o))
theorem shardAt (i j : I) (w : List Op) :
    localOps i (shard j w) = if i = j then w else [] := by
  induction w with
  | nil => simp [shard,localOps]
  | cons o w ih =>
    change localOps i ((j,o)::shard j w) = _
    rw [localOps,ih]; split <;> simp

def build (is : List I) (w : I → List Op) := is.flatMap fun i => shard i (w i)
theorem buildAt (is : List I) (h : is.Nodup) (w : I → List Op) (i : I) :
    localOps i (build is w) = if i ∈ is then w i else [] := by
  induction is with
  | nil => simp [build,localOps]
  | cons j is ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    change localOps i (shard j (w j) ++ build is w) = _
    rw [projAppend,ih d,shardAt]
    by_cases e : i = j
    · subst i; simp [n]
    · simp [e]

def live (i : Fin 5) : List Op := six[i.val]'(by have := i.isLt; change i.val < 6; omega)
def tab (w : List Op) := (safe.run w (some false),safe.run w (some true))
theorem liveDistinct : ∀ i j, tab (live i) = tab (live j) → i = j := by decide
theorem liveOK : ∀ i, tab (live i) ≠ (none,none) := by decide
theorem liveAll (w : List Op) (h : tab w ≠ (none,none)) : ∃ i, tab w = tab (live i) := by
  obtain ⟨x,k,e⟩ := List.mem_map.mp (sixCover w)
  have eq := (safe.tableEq si (by rintro (_|(_|_)) <;> decide) x w).mp e
  unfold tab at *
  rw [← eq] at h ⊢
  exact (by decide : ∀ x ∈ six, tab x ≠ (none,none) → ∃ i, tab x = tab (live i)) x k h

abbrev Code (I : Type) := Option (I → Fin 5)
def exampleOf (a : I) (is : List I) : Code I → Prog I
 | none => [(a,free),(a,free)]
 | some f => build is (fun i => live (f i))

variable (a : I) (is : List I) (nd : is.Nodup) (full : ∀ i, i ∈ is)
theorem badRep : Dead (exampleOf a is none) := by
  refine (dead_iff _).mpr ⟨a,?_⟩
  intro b; simp [atCell,exampleOf,localOps]; cases b <;> rfl

include nd full in
theorem goodRep (f : I → Fin 5) : ¬ Dead (exampleOf a is (some f)) := by
  rw [dead_iff]
  rintro ⟨i,h⟩
  simp only [atCell,exampleOf,buildAt is nd,full,ite_true] at h
  exact liveOK (f i) (Prod.ext (h false) (h true))

include nd full in
theorem uniqueRep : Function.Injective (fun c => runMany (exampleOf a is c)) := by
  rintro (_|f) (_|g) h <;> dsimp only at h
  · rfl
  · exact (goodRep a is nd full g (fun s => by rw [← h,badRep])).elim
  · exact (goodRep a is nd full f (fun s => by rw [h,badRep])).elim
  · have k := ((exactProduct ..).mp h).resolve_left fun p => goodRep a is nd full f p.1
    congr 1
    funext i
    have e (b : Bool) := congrFun (congrFun k i) b
    simp only [atCell,exampleOf,buildAt is nd,full,ite_true] at e
    exact liveDistinct _ _ (Prod.ext (e false) (e true))

include nd full in
theorem coverRep (w : Prog I) : ∃ c, runMany w = runMany (exampleOf a is c) := by
  by_cases z : Dead w
  · exact ⟨none,(exactProduct ..).mpr (.inl ⟨z,badRep a is⟩)⟩
  have pick (i : I) : ∃ k, tab (localOps i w) = tab (live k) := by
    apply liveAll
    intro h
    apply z; apply (dead_iff w).mpr
    refine ⟨i,?_⟩
    rintro (_|_)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  refine ⟨some (fun i => Classical.choose (pick i)), (exactProduct ..).mpr (.inr ?_)⟩
  funext i b
  simp only [exampleOf,atCell,buildAt is nd,full,ite_true]
  cases b
  · exact congrArg Prod.fst (Classical.choose_spec (pick i))
  · exact congrArg Prod.snd (Classical.choose_spec (pick i))

theorem chain (u v : Prog I) (s : Mem I) :
    runMany (u ++ v) s = (runMany u s).bind (runMany v) := by
  induction u generalizing s with
  | nil => rfl
  | cons p w ih =>
    cases p
    rw [List.cons_append,runMany,runMany]
    split <;> simp [ih]

def empty : Mem I := fun _ => false
def setup (l : List I) (s : Mem I) := build l (fun i => if s i then [alloc false] else [])
include nd full in
theorem setupOK (s : Mem I) : runMany (setup is s) empty = some s := by
  rw [factor]
  intro i
  simp only [atCell,setup,buildAt is nd,full,ite_true]
  cases s i <;> rfl

def after (w : Prog I) (s : Option (Mem I)) := (s.bind (runMany w)).isSome
theorem distinguish (x y : Option (Mem I)) :
    (∀ w, after w x = after w y) ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl _; rfl⟩
  have k := h []
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · rename_i s t
    congr 1; funext i
    have p (m : Mem I) : after [(i,read)] (some m) = m i := by
      unfold after
      rw [Option.bind_some,runMany]
      cases m i <;> rfl
    exact (p s).symm.trans ((h _).trans (p t))

def equivalent (u v : Prog I) :=
  ∀ p k : Prog I, (runMany ((p++u)++k) empty).isSome =
    (runMany ((p++v)++k) empty).isSome

include nd full in
theorem context (u v : Prog I) : equivalent u v ↔ runMany u = runMany v := by
  constructor
  · intro h; funext s
    apply (distinguish ..).mp
    intro k
    have e := h (setup is s) k
    rwa [chain,chain (setup is s ++ v),chain,chain,setupOK is nd full] at e
  · intro e p k
    rw [chain,chain (p++v),chain,chain,e]

def ok (w : Prog I) (s : Mem I) := ∃ t, runMany w s = some t

theorem early (i : I) (w : Prog I) (s : Mem I) (owned : s i = true) (valid : ok w s) :
    ok ((i,free)::w) s ↔ localOps i w = [] := by
  obtain ⟨t,p⟩ := valid
  have q := (factor ..).mp p
  constructor
  · rintro ⟨u,h⟩
    have k := (factor ..).mp h i
    have l := q i
    simp only [atCell,localOps,ite_true,owned] at k l
    cases e : localOps i w with
    | nil => rfl
    | cons o v =>
      rw [e] at k l
      change safe.run v (safe.step (some false) o) = _ at k
      change safe.run v (safe.step (some true) o) = _ at l
      cases o <;> simp [safe,Machine.run] at k l
      all_goals first | (have := stuck v; unfold Machine.run at this; simp [safe] at this; grind) | contradiction
  · intro z
    refine ⟨fun j => if j = i then false else t j,(factor ..).mpr ?_⟩
    intro j
    by_cases e : j = i
    · subst j; simp only [atCell,localOps,ite_true,owned,z]; rfl
    · simpa [atCell,localOps,e] using q j

end Many

def alias (w : Prog Bool) : Prog Bool := w.map (fun p => (false,p.2))
theorem aliasGap :
    let u : Prog Bool := [(false,alloc false),(true,read)]
    let v : Prog Bool := [(true,read),(false,alloc false)]
    (∀ i, localOps i u = localOps i v) ∧
    (runMany (alias u) empty).isSome ≠ (runMany (alias v) empty).isSome := by decide

def permitted (current : Option Nat) (ticket : Nat) := current = some ticket
theorem stale (n : Nat) :
    (some n).isSome = (some (n+1)).isSome ∧
    permitted (some n) n ∧ ¬ permitted (some (n+1)) n := by simp [permitted]
theorem ticketLower {B : Type} (f : Nat → B)
    (h : ∀ i j, f i = f j → ∀ t, permitted (some i) t ↔ permitted (some j) t) :
    Function.Injective f := by
  intro i j e
  exact Option.some.inj ((h i j e j).mpr rfl)


inductive Event where | alloc | save | free | use
open Event (save use)
structure Device where
  next : Nat
  live : Option Nat
  held : Option Nat

def tick (s : Device) : Event → Option Device
 | .alloc => if s.live.isSome then none else some ⟨s.next+1,some s.next,s.held⟩
 | .free => if s.live.isSome then some {s with live := none} else none
 | .save => if s.live.isSome then some {s with held := s.live} else none
 | .use => if s.live.isSome && s.live == s.held then some s else none

def compact (s : Device) :=
  (s.live.isSome,s.held.isSome,s.live == s.held)

def Fresh (s : Device) := (∀ n, s.held = some n → n < s.next)
def flag (x : Bool × Bool × Bool) : Event → Option (Bool × Bool × Bool)
 | .alloc => if x.1 then none else some (true,x.2.1,false)
 | .free => if x.1 then some (false,x.2.1,!x.2.1) else none
 | .save => if x.1 then some (true,true,true) else none
 | .use => if x.1 && x.2.2 then some x else none

theorem compress (s : Device) (h : Fresh s) (e : Event) :
    (tick s e).map compact = flag (compact s) e := by
  rcases s with ⟨n,l,t⟩
  cases e <;> cases l <;> cases t <;> simp [Fresh,compact,flag,tick] at * <;> grind

theorem keepFresh (s s' : Device) (e : Event) (h : Fresh s)
    (k : ∀ n, s.live = some n → n < s.next) (step : tick s e = some s') :
    Fresh s' ∧ ∀ n, s'.live = some n → n < s'.next := by
  rcases s with ⟨n,l,t⟩
  cases e <;> simp only [tick] at step <;> split at step <;> cases step <;> simp only [Fresh] at * <;> grind


def small (s : Device) : Option Bool :=
  if s.live.isSome then some (s.live == s.held) else none

def machine : Machine (Option (Option Bool)) Event Bool where
 start := some none
 obs := Option.isSome
 step
  | some none, .alloc => some (some false)
  | some (some _), .free => some none
  | some (some _), .save => some (some true)
  | some (some true), .use => some (some true)
  | _,_ => none

theorem smStep (s : Device) (h : Fresh s) (e : Event) :
    (tick s e).map small = machine.step (some (small s)) e := by
  rcases s with ⟨n,l,t⟩
  cases e <;> cases l <;> cases t <;> simp [Fresh,small,machine,tick] at * <;> grind

def execute : List Event → Device → Option Device
  | [],s => some s
  | e::w,s => (tick s e).bind (execute w)

theorem smRun (s : Device) (h : Fresh s) (k : ∀ n, s.live = some n → n < s.next)
    (w : List Event) : (execute w s).map small = machine.run w (some (small s)) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    change ((tick s e).bind (execute w)).map small = machine.run w (machine.step (some (small s)) e)
    rw [← smStep s h]
    cases a : tick s e with
    | none =>
      have stop (l : List Event) : machine.run l none = none := by
        induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      exact (stop w).symm
    | some t =>
      obtain ⟨y,z⟩ := keepFresh s t e h k a
      exact ih t y z

theorem smSep : machine.Sep := by
  intro x y h
  have a := h []
  have b := h [.free]
  have c := h [.use]
  rcases x with _|(_|(_|_)) <;> rcases y with _|(_|(_|_)) <;> first | rfl | contradiction

theorem smMin {n : Nat} {code : List Event → Fin n} (h : Enough machine.Future code) : 4 ≤ n := by
  apply lower [[],[.alloc],[.alloc,.save],[.use]] _ h
  simp only [machine.right smSep]
  decide

end MemoryObservation
