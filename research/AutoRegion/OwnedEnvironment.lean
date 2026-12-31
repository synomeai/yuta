import ResourceMap
namespace AutoRegion.Owned
open Yuta.Term Yuta.Admission IssuedMemory ResourceMap Joint.Closure
open Joint (Ptr Below limit)
open HeapRelation (World)
open Surface.Machine (used Value)
open Research.Ownership (noneHeld active)
variable {vs : List Value} {S : Scope} {u : Uses} {W : World vs}

/-! Derive the ownership graph from actual cells (including closure frames).
Every region reference uses depth zero. The address is its payload handle.
The edge-erasing variant is private and used only for the regression proof. -/
def ref (i : Nat) : Regions.Ref := ⟨0,i⟩
def pos (W : World vs) (i : Nat) : Ptr := W.ps[i]?.getD none
def roots (S : Scope) (W : World vs) : IssuedMemory.Env := fun i =>
  if i < S.names.length then (pos W i).map ref else none
private def links (full : Bool) (b : Joint.Closure.Cell) : List Regions.Ref :=
  if full then b.children.filterMap (Option.map ref) else []
private def project (full : Bool) (W : World vs) : Regions.Heap := fun p =>
  W.actual[p.slot]?.map fun b => ⟨p.slot,links full b⟩

def graph (W : World vs) := project true W

def Own (S : Scope) (u : Uses) (W : World vs) (x : Nat) :=
  ∃ i, S.names[i]? = some (.pass .linear) ∧ used u i ∧ pos W i = some x
def Account (S : Scope) (u : Uses) (W : World vs) :=
  ∀ x, (∃ k, W.rights x = some k) ↔ Own S u W x
def Unique (S : Scope) (u : Uses) (W : World vs) :=
  ∀ i j x, S.names[i]? = some (.pass .linear) → used u i → pos W i = some x →
    j < S.names.length → used u j → pos W j = some x → j = i
def NoEdge (S : Scope) (u : Uses) (W : World vs) :=
  ∀ (i : Nat) b x, W.actual[i]? = some b → some x ∈ b.children → ¬ Own S u W x

theorem rootEq (x : Nat) :
    Holds S (roots S W) Regions.Ref.slot u x ↔ Own S u W x := by
  constructor
  · rintro ⟨i,p,l,d,h,rfl⟩
    have lt := (List.getElem?_eq_some_iff.mp l).choose
    simp only [roots,ite_eq_left lt] at h
    obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨i,l,d,e⟩
  · rintro ⟨i,l,d,e⟩
    have lt := (List.getElem?_eq_some_iff.mp l).choose
    exact ⟨i,ref x,l,d,by simp [roots,lt,e],rfl⟩

private theorem necessary {env loc h}
    (a : Fits S env loc u h W.mem W.rights W.frame)
    (slot : ∀ i, i < S.names.length → pos W i = (env i).map loc) :
    Account S u W ∧ Unique S u W := by
  constructor
  · intro x
    rw [a.assigned]
    constructor
    · rintro ⟨i,p,l,d,e,rfl⟩
      refine ⟨i,l,d,?_⟩
      rw [slot i (List.getElem?_eq_some_iff.mp l).choose,e]; rfl
    · rintro ⟨i,l,d,e⟩
      rw [slot i (List.getElem?_eq_some_iff.mp l).choose] at e
      obtain ⟨p,g,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨i,p,l,d,g,rfl⟩
  · intro i j x l d e lt dj ej
    rw [slot i (List.getElem?_eq_some_iff.mp l).choose] at e
    rw [slot j lt] at ej
    obtain ⟨p,g,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨q,k,eq⟩ := Option.map_eq_some_iff.mp ej
    exact a.privateRoot i p l d g j q dj k eq

theorem size (W : World vs) : W.actual.size = W.logical.size := by
  simpa using W.matchHeap.size.symm

private theorem present {full} {x : Nat} (lt : x < W.actual.size) :
    Regions.Present (project full W) (ref x) := by
  simp [Regions.Present,project,ref,lt]

private theorem link {full b q} (e : q ∈ links full b) :
    ∃ x, full = true ∧ some x ∈ b.children ∧ q = ref x := by
  cases full with
  | false => simp [links] at e
  | true =>
    obtain ⟨p,h,k⟩ := List.mem_filterMap.mp (show q ∈ b.children.filterMap (Option.map ref) from e)
    obtain ⟨x,rfl,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨x,rfl,h,rfl⟩

private theorem construct {full} (acc : Account S u W) (uniq : Unique S u W)
    (edge : full = true → NoEdge S u W) :
    Fits S (roots S W) Regions.Ref.slot u (project full W) W.mem W.rights W.frame := by
  have atRoot {i p} (hit : roots S W i = some p) :
      i < S.names.length ∧ pos W i = some p.slot ∧ p = ref p.slot := by
    unfold roots at hit
    split at hit
    · obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨by assumption,h,rfl⟩
    · contradiction
  refine ⟨W.valid,fun x => (acc x).trans (rootEq x).symm,?_,?_,?_,?_,?_⟩
  · intro p n hit q mem
    obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨x,_,child,rfl⟩ := link mem
    exact ⟨Nat.zero_le _,present (W.matchHeap.closed (Joint.Closure.closed W.closed) e _ child)⟩
  · intro p n hit
    obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    have lt := (Array.getElem?_eq_some_iff.mp e).choose
    rw [size] at lt
    rw [W.backed,ite_eq_left lt]
  · intro i p _ hit
    obtain ⟨_,e,k⟩ := atRoot hit
    rw [k]
    apply present
    rw [size]
    have b := (W.values.slot i).bound
    unfold pos at e
    rw [e] at b
    exact b
  · intro i p l d hit j q dj hit' eq
    obtain ⟨_,e,_⟩ := atRoot hit
    obtain ⟨lt,f,_⟩ := atRoot hit'
    exact uniq i j p.slot l d e lt dj (by rw [f,eq])
  · intro p n hit q mem own
    obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨x,on,child,rfl⟩ := link mem
    exact edge on _ _ _ e child ((rootEq x).mp own)

theorem rootsAt (i) (lt : i < S.names.length) :
    pos W i = (roots S W i).map Regions.Ref.slot := by
  simp [roots,lt,ref,Option.map_map,Function.comp_def]

/-- Quantifying over an arbitrary graph loses precisely the incoming-edge test. -/
theorem exactOld :
    (∃ env loc h, Fits S env loc u h W.mem W.rights W.frame ∧
      ∀ i, i < S.names.length → pos W i = (env i).map loc) ↔ Account S u W ∧ Unique S u W :=
  ⟨by rintro ⟨_,_,_,a,b⟩; exact necessary a b,
   fun e => ⟨_,_,_,construct (full := false) e.1 e.2 (by simp),rootsAt⟩⟩

def Safe (S : Scope) (u : Uses) (W : World vs) :=
  Fits S (roots S W) Regions.Ref.slot u (graph W) W.mem W.rights W.frame

theorem exactFull :
    Safe S u W ↔ Account S u W ∧ Unique S u W ∧ NoEdge S u W := by
  refine ⟨fun a => ⟨(necessary a rootsAt).1,(necessary a rootsAt).2,?_⟩,
    fun e => construct (full := true) e.1 e.2.1 (fun _ => e.2.2)⟩
  intro i b x hit child owned
  have e : graph W (ref i) = some ⟨i,links true b⟩ := by simp [graph,project,ref,hit]
  exact a.fields _ _ e (ref x) (List.mem_filterMap.mpr ⟨some x,child,rfl⟩) ((rootEq x).mpr owned)

theorem emptyCondition (W : World vs) : Safe {} u W ↔ W.rights = noneHeld := by
  rw [exactFull]
  constructor
  · intro e
    funext x
    cases v : W.rights x with
    | none => rfl
    | some k =>
      obtain ⟨i,l,_⟩ := (e.1 x).mp ⟨k,v⟩
      simp at l
  · intro e
    simp [Account,Own,Unique,NoEdge,e,noneHeld]



/-- The only checks for a spent linear pointer. They refer directly to
the live heap and the physical ticket set, including closure captures. -/
def Local (S : Scope) (u : Uses) (W : World vs) (i : Nat) : Prop :=
  S.names[i]? = some (.pass .linear) → used u i →
  match pos W i with
  | none => True
  | some x => (W.rights x).isSome = true ∧
      (∀ j : Fin S.names.length, used u j → pos W j = some x → j.val = i) ∧
      (∀ k : Fin W.actual.size, some x ∉ W.actual[k].children)

def Covers (S : Scope) (u : Uses) (W : World vs) :=
  ∀ x : Fin W.actual.size, (W.rights x).isSome = true →
    ∃ i : Fin S.names.length, S.names[i.val]? = some (.pass .linear) ∧
      used u i ∧ pos W i = some x.val

/-- Prefix construction. The history is erased by Lean. -/
inductive Slots (S : Scope) (u : Uses) (W : World vs) : Nat → Prop where
  | empty : Slots S u W 0
  | next {i} (prev : Slots S u W i) (own : Local S u W i) : Slots S u W (i+1)

theorem prefix_iff (n) : Slots S u W n ↔ ∀ i : Fin n, Local S u W i := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => .empty⟩
  | succ n ih =>
    constructor
    · intro b i
      cases b
      rename_i prev own
      by_cases lt : i.val < n
      · exact ih.mp prev ⟨_,lt⟩
      · have e : i.val = n := by omega
        rw [e]; exact own
    · intro all
      exact .next (ih.mpr (fun i => all i.castSucc)) (all ⟨n,Nat.lt_succ_self n⟩)

abbrev Ready (S : Scope) (u : Uses) (W : World vs) :=
  Slots S u W S.names.length ∧ Covers S u W

theorem complete : Ready S u W ↔ Safe S u W := by
  rw [exactFull]
  constructor
  · rintro ⟨built,covers⟩
    have check {i x} (l : S.names[i]? = some (.pass .linear)) (d : used u i)
        (e : pos W i = some x) :
        (W.rights x).isSome = true ∧
        (∀ j : Fin S.names.length, used u j → pos W j = some x → j.val = i) ∧
        (∀ k : Fin W.actual.size, some x ∉ W.actual[k].children) := by
      have a := (prefix_iff _).mp built ⟨i,(List.getElem?_eq_some_iff.mp l).choose⟩ l d
      simp only [e] at a
      exact a
    refine ⟨fun x => ?_,fun i j x l d e lt => (check l d e).2.1 ⟨j,lt⟩,?_⟩
    · constructor
      · rintro ⟨k,h⟩
        obtain ⟨_,v,hit⟩ := Research.Ownership.current W.valid h
        rw [W.backed] at hit
        split at hit
        · rename_i lt
          obtain ⟨i,p⟩ := covers ⟨x,by rw [size]; exact lt⟩ (by simp [h])
          exact ⟨i,p⟩
        · contradiction
      · rintro ⟨i,l,d,e⟩
        exact Option.isSome_iff_exists.mp (check l d e).1
    · rintro i b x hit child ⟨j,l,d,e⟩
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      exact (check l d e).2.2 ⟨i,lt⟩ child
  · rintro ⟨acc,uniq,edges⟩
    refine ⟨(prefix_iff _).mpr ?_,?_⟩
    · intro i l d
      cases e : pos W i with
      | none => trivial
      | some x =>
        have own : Own S u W x := ⟨i,l,d,e⟩
        exact ⟨Option.isSome_iff_exists.mpr ((acc x).mpr own),
          fun j => uniq _ _ _ l d e j.isLt,
          fun k hit => edges k _ x (Array.getElem?_eq_getElem k.isLt) hit own⟩
    · intro x h
      obtain ⟨i,l,d,e⟩ := (acc x).mp (Option.isSome_iff_exists.mp h)
      exact ⟨⟨i,(List.getElem?_eq_some_iff.mp l).choose⟩,l,d,e⟩


private instance (i : Nat) : Decidable (Local S u W i) := by
  unfold Local used
  cases pos W i <;> infer_instance

private instance : Decidable (Covers S u W) := by
  unfold Covers used
  infer_instance

private instance : Decidable (Ready S u W) := by
  unfold Ready
  rw [prefix_iff]
  infer_instance

/-- A sealed frame has one runtime field, the machine world. Its slot
construction and exact ticket accounting are proof-only. -/
inductive Runtime (S : Scope) (u : Uses) (vs : List Value) : Type where
  | certify (world : World vs) (slots : Slots S u world S.names.length)
      (cover : Covers S u world) : Runtime S u vs

def Runtime.world : Runtime S u vs → World vs
  | .certify w _ _ => w

theorem Runtime.safe (e : Runtime S u vs) : Safe S u e.world := by
  cases e with | certify _ b c => exact complete.mp ⟨b,c⟩

def build? (S : Scope) (u : Uses) (W : World vs) : Option (Runtime S u vs) :=
  if p : Ready S u W then some (.certify W p.1 p.2) else none

theorem build_iff : (build? S u W).isSome = true ↔ Safe S u W := by
  rw [← complete]
  unfold build?
  split
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩
  · exact ⟨by simp,fun p => by contradiction⟩


theorem Runtime.ofSafe (a : Safe S u W) : Nonempty (Runtime S u vs) :=
  ⟨.certify W (complete.mpr a).1 (complete.mpr a).2⟩

def wrap (W : World vs) (a : Safe S u W) : Runtime S u vs :=
  .certify W (complete.mpr a).1 (complete.mpr a).2

def all : Uses := fun _ => 1

def Runtime.specialize (e : Runtime S all vs) (cap : Yuta.Typing.Budget S.frame u) :
    Runtime S u vs := wrap e.world (e.safe.budget cap)

variable {D : Fams} {T : Scope} {t : Expr}

theorem movedBudget {D : Fams} {T : Scope} (p : ResourceMap.Map D S T)
    (cap : Yuta.Typing.Budget S.frame u) : Yuta.Typing.Budget T.frame (p.ren.pull u) := by
  intro j b hit
  simp only [Scope.frame,List.getElem?_map] at hit
  obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases z : p.ren.back j with
  | none => rw [p.ren.pullNo z]; exact p.fresh _ _ z e
  | some i =>
    rw [p.ren.pullAt z]
    have s : S.names[i]? = some m := by rw [← mode p.change i,p.ren.only i j z]; exact e
    exact cap i ⟨m,.univ 0⟩ (by simp [Scope.frame,s])



theorem reindex (p : ResourceMap.Map D S T) :
    roots S (restrictWorld S p.ren W) = roots T W ∘ p.ren.to := by
  funext i
  have mapped := mode p.change i
  by_cases hi : i < S.names.length
  · have valid := (List.getElem?_eq_some_iff.mp
      (mapped.trans (List.getElem?_eq_getElem hi))).choose
    simp [roots,pos,restrictWorld,ResourceMap.gather,hi,valid]
  · have no : ¬ p.ren.to i < T.names.length := by
      intro lt
      rw [List.getElem?_eq_getElem lt,List.getElem?_eq_none (Nat.le_of_not_lt hi)] at mapped
      contradiction
    simp [roots,hi,no]

def pull (p : ResourceMap.Map D S T) (e : Runtime T (p.ren.pull u) vs) :
    Runtime S u (gather S p.ren vs .absent) :=
  wrap (restrictWorld S p.ren e.world) (by
    unfold Safe
    rw [reindex p]
    exact reflect p.change e.safe)

/-- No destination issuance and no heap checks after initial registration. -/
def oldOnly (p : ResourceMap.Map D S T) (q : Issued D S t) (e : Runtime T all vs) :
    Runtime S q.cost.den (gather S p.ren vs .absent) :=
  pull p (e.specialize (movedBudget p q.budget))

theorem oldOnly_safe (p : ResourceMap.Map D S T) (q : Issued D S t) (e : Runtime T all vs) :
    Safe S q.cost.den (restrictWorld S p.ren e.world) := (oldOnly p q e).safe

def initial : World [] where
  logical := #[]
  actual := #[]
  ps := []
  mem := Research.Ownership.empty
  rights := noneHeld
  frame := noneHeld
  values := .nil
  closed := by intro i b hit; simp at hit
  backed := by simp [Joint.Backed,Joint.BackedSize,Research.Ownership.empty]
  valid := Research.Ownership.initial
  matchHeap := ⟨by simp,fun i => by simp; exact .missing⟩

def empty (u : Uses) : Runtime {} u [] :=
  wrap initial ((emptyCondition initial).mpr rfl)

end AutoRegion.Owned

namespace AutoRegion.ResourceMap
open Yuta.Term Yuta.Admission HeapRelation Owned
open Joint.Closure (old)
variable {D : Fams} {S U : Scope} {t : Expr} {τ : Yuta.Metatheory.Sub} {vs : List Surface.Machine.Value}

theorem linked (p : Map D S U) (ready : Yuta.Typing.Ready D.sig) (known : Known D U)
    (src : Issued D S t) (dst : Issued D U (Yuta.Metatheory.run p.ren.sub t))
    (fr : Environment dst τ vs) (input : Runtime U dst.cost.den vs) :
    let W := input.world
    let ps := gather S p.ren W.ps none
    let fn := CompactCapture.compileDirect src
    Issued.Transports p.ren src dst ∧
    Safe S src.cost.den (restrictWorld S p.ren W) ∧
    ∃ total : ∃ i, Yuta.Decision.Direct.Succeeds (old i (.term ps fn W.actual)),
    ∃ v z, Observes D v z ∧
      Represents (restrictWorld S p.ren W) v (Joint.Closure.executeIn ps fn W.actual total) ∧
      Represents W z (executeOpen ready dst fr W) := by

  have tr := p.change.commutes ready known src dst
  have target := (congrArg (fun u => Safe U u input.world) tr.2.1).mp input.safe
  have srcOwn : Safe S src.cost.den (restrictWorld S p.ren input.world) :=
    (Owned.pull p (wrap input.world target)).safe
  exact ⟨tr,srcOwn,(cached p ready known src dst fr srcOwn input.world).2⟩
end AutoRegion.ResourceMap


namespace AutoRegion.Owned.Tests
open Yuta.Term Yuta.Admission IssuedMemory Joint.Closure
open HeapRelation (World)
open Surface.Machine (used)
open Research.Ownership (noneHeld active)

def mem : Research.Ownership.Heap := fun i => ⟨0,if i < 1 then some i else none⟩
def one (localOwn : Bool) : World [] where
  logical := #[.node "B" 0 []]
  actual := #[.node "B" 0 []]
  ps := []
  mem := mem
  rights := if localOwn then active mem else noneHeld
  frame := if localOwn then noneHeld else active mem
  values := .nil
  closed := by
    intro i b hit
    cases i with
    | zero => cases hit; intro p hp; contradiction
    | succ i => simp at hit
  backed := fun _ => rfl
  valid := by
    intro i
    cases localOwn
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  matchHeap := by
    refine ⟨by simp,fun i => ?_⟩
    cases i with
    | zero => simp only [Array.getElem?_map]; exact .node
    | succ i => simp; exact .missing

theorem sameProgram {D : Fams} {t : Expr} (q : Issued D {} t) :
    Safe {} q.cost.den (one false) ∧
    ¬ Safe {} q.cost.den (one true) := by
  rw [emptyCondition, emptyCondition]
  exact ⟨rfl,fun e => by have h := congrFun e 0; contradiction⟩


def mem2 : Research.Ownership.Heap := fun i => ⟨0,if i < 2 then some i else none⟩
def child : World [.node "B" 0 []] where
  logical := #[.node "B" 0 [],.node "R" 0 [some 0]]
  actual := #[.node "B" 0 [],.node "R" 0 [some 0]]
  ps := [some 0]
  mem := mem2
  rights i := if i = 0 then some 0 else none
  frame i := if i = 0 then none else active mem2 i
  values := .cons (.node (ps := []) rfl .nil) .nil
  closed := by
    intro i b hit
    match i with
    | 0 => cases hit; intro p hp; contradiction
    | 1 =>
      cases hit
      intro p hp
      have eq : p = some 0 := List.mem_singleton.mp hp
      subst p; decide
    | i+2 => simp at hit
  backed := fun _ => rfl
  valid := by
    intro i
    cases i with
    | zero => exact .inr ⟨rfl,rfl⟩
    | succ i => exact .inl ⟨rfl,rfl⟩
  matchHeap := by
    refine ⟨by simp,fun i => ?_⟩
    simp only [Array.getElem?_map]
    match i with
    | 0 => exact .node
    | 1 => exact .node
    | i+2 => simp; exact .missing

def sc : Scope := { names := [.pass .linear] }
def demand : Uses := fun _ => 1
theorem hiddenEdge :
    (∃ env loc h, Fits sc env loc demand h child.mem child.rights child.frame ∧
      ∀ i, i < sc.names.length → pos child i = (env i).map loc) ∧
    ¬ Safe sc demand child := by
  constructor
  · apply exactOld.mpr
    constructor
    · intro x
      constructor
      · rintro ⟨k,e⟩
        change (if x = 0 then some 0 else none) = some k at e
        split at e
        · subst x; exact ⟨0,rfl,by unfold used demand; decide,rfl⟩
        · contradiction
      · rintro ⟨i,l,_,p⟩
        cases i with
        | zero =>
          change some 0 = some x at p
          cases p; exact ⟨0,rfl⟩
        | succ i => simp [sc] at l
    · intro i j x l _ _ lt _ _
      simp [sc] at lt
      cases i with
      | zero => omega
      | succ i => simp [sc] at l
  · intro a
    exact (exactFull.mp a).2.2 1 (.node "R" 0 [some 0]) 0 rfl
      (List.mem_singleton.mpr rfl) ⟨0,rfl,by unfold used demand; decide,rfl⟩
#print axioms hiddenEdge


theorem rejected : Owned.build? sc demand child = none := by
  have no := mt (build_iff (S := sc) (u := demand) (W := child)).mp hiddenEdge.2
  cases hit : Owned.build? sc demand child with
  | none => rfl
  | some _ => exact (no (by rw [hit]; rfl)).elim

#guard (Owned.build? {} demand initial).isSome
#guard (Owned.build? {} demand (one false)).isSome
#guard (Owned.build? {} demand (one true)).isNone
#guard (Owned.build? sc demand child).isNone
#print axioms rejected
#print axioms sameProgram
#print axioms exactOld
#print axioms exactFull
#print axioms complete
#print axioms oldOnly_safe
#print axioms ResourceMap.linked
end AutoRegion.Owned.Tests



namespace AutoRegion.Owned
open Yuta.Term Yuta.Admission IssuedMemory
open HeapRelation (World)
open Surface.Machine (used Value)
open Research.Ownership (Rights Valid noneHeld)
variable {vs : List Value} {S T : Scope} {u : Uses} {W : World vs}
  {v : Value} {p : Joint.Ptr} {x gen : Nat} {b : YutaUsage.Mode}

def extend (W : World vs) (p : Joint.Ptr) (rep : Joint.Rep W.logical v p)
    (a f : Rights) (ok : Valid W.mem a f) : World (v::vs) where
  logical := W.logical
  actual := W.actual
  ps := p :: W.ps
  mem := W.mem
  rights := a
  frame := f
  values := .cons rep W.values
  closed := W.closed
  backed := W.backed
  valid := ok
  matchHeap := W.matchHeap

theorem extendRoots (names : T.names = b :: S.names)
    (rep : Joint.Rep W.logical v p) {a f} (ok : Valid W.mem a f) :
    roots T (extend W p rep a f ok) = IssuedMemory.push (p.map ref) (roots S W) := by
  funext i
  cases i <;> simp [roots,pos,extend,names,IssuedMemory.push]

/-- Shared or erased bindings do not transfer a ticket. -/
def share (e : Runtime S (Yuta.Metatheory.tail u) vs) (names : T.names = b :: S.names)
    (p : Joint.Ptr) (rep : Joint.Rep e.world.logical v p)
    (free : ∀ x, p = some x → used u 0 → b ≠ .pass .linear ∧ e.world.rights x = none) :
    Runtime T u (v::vs) :=
  wrap (extend e.world p rep _ _ e.world.valid) (by
    unfold Safe
    rw [extendRoots names]
    refine e.safe.share names ?_
    intro q hit d
    obtain ⟨i,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
    have k := rep.bound
    rw [eq] at k
    have lt : i < e.world.actual.size := by rw [size]; exact k
    exact ⟨(free i eq d).1,present lt,(free i eq d).2⟩)

def accept (W : World vs) (x : Nat) (rep : Joint.Rep W.logical v (some x))
    (grant : W.frame x = some gen) : World (v::vs) :=
  extend W (some x) rep (Research.Ownership.put W.rights x (some gen))
    (Research.Ownership.put W.frame x none)
    (Research.Ownership.Join.comm (Research.Ownership.transfer
      (Research.Ownership.Join.comm W.valid) grant))

theorem acceptSafe (base : Safe S (Yuta.Metatheory.tail u) W)
    (names : T.names = .pass .linear :: S.names)
    (rep : Joint.Rep W.logical v (some x)) (grant : W.frame x = some gen)
    (paid : used u 0)
    (distinct : ∀ i, i < S.names.length → used (Yuta.Metatheory.tail u) i → pos W i ≠ some x)
    (noEdge : ∀ (i : Nat) c, W.actual[i]? = some c → some x ∉ c.children) :
    Safe T u (accept W x rep grant) := by
  obtain ⟨acc,uniq,edges⟩ := exactFull.mp base
  have own (y : Nat) : Own T u (accept W x rep grant) y ↔ y = x ∨ Own S (Yuta.Metatheory.tail u) W y := by
    constructor
    · rintro ⟨(_|i),l,d,h⟩
      · exact .inl (Option.some.inj h).symm
      · exact .inr ⟨i,by simpa [names] using l,d,h⟩
    · rintro (rfl|⟨i,l,d,h⟩)
      · exact ⟨0,by simp [names],paid,rfl⟩
      · exact ⟨i+1,by simp [names,l],d,h⟩
  apply exactFull.mpr
  refine ⟨fun y => ?_,?_,?_⟩
  · rw [own]
    change (∃ k, Research.Ownership.put W.rights x (some gen) y = some k) ↔ _
    by_cases eq : y = x
    · simp [Research.Ownership.put,eq]
    · simp only [Research.Ownership.put,eq,false_or]; exact acc y
  · rintro (_|i) (_|j) y l d e lt dj f
    · rfl
    · have eq : x = y := Option.some.inj e
      exact (distinct j (by simpa [names] using lt) dj (eq.symm ▸ (show pos W j = some y from f))).elim
    · have eq : x = y := Option.some.inj f
      have lin : S.names[i]? = some (.pass .linear) := by simpa [names] using l
      exact (distinct i (List.getElem?_eq_some_iff.mp lin).choose d
        (eq.symm ▸ (show pos W i = some y from e))).elim
    · exact congrArg Nat.succ (uniq i j y (by simpa [names] using l) d e
        (by simpa [names] using lt) dj f)
  · intro i c y hit child held
    rcases (own y).mp held with rfl|prior
    · exact noEdge i c hit child
    · exact edges i c y hit child prior

/-- The caller transfers its generation ticket to the new binding.
The old slot and edge checks are local to the new address. -/
def take (e : Runtime S (Yuta.Metatheory.tail u) vs) (names : T.names = .pass .linear :: S.names)
    (x : Nat) (rep : Joint.Rep e.world.logical v (some x)) (grant : e.world.frame x = some gen)
    (paid : used u 0)
    (distinct : ∀ i, i < S.names.length → used (Yuta.Metatheory.tail u) i → pos e.world i ≠ some x)
    (noEdge : ∀ (i : Nat) c, e.world.actual[i]? = some c → some x ∉ c.children) :
    Runtime T u (v::vs) :=
  wrap _ (acceptSafe e.safe names rep grant paid distinct noEdge)
end AutoRegion.Owned


namespace AutoRegion.Owned.Tests
open Yuta.Term Yuta.Admission
private def base : Runtime {} (Yuta.Metatheory.tail demand) [] :=
  wrap (one false) ((emptyCondition _).mpr rfl)

private def atom : Surface.Machine.Value := .node "B" 0 []
def moved : Runtime sc demand [atom] :=
  take (gen := 0) base rfl 0 (.node (ps := []) rfl .nil) rfl
    (by unfold Surface.Machine.used demand; decide)
    (by intro i lt; simp at lt)
    (by
      intro i b hit
      change (#[Joint.Closure.Cell.node "B" 0 []])[i]? = some b at hit
      cases i with
      | zero => cases hit; simp [Joint.BoxOf.children]
      | succ i => simp at hit)

#guard moved.world.ps == [some 0]
#guard moved.world.rights 0 == some 0
#guard moved.world.frame 0 == none
#guard (Owned.build? sc demand moved.world).isSome

private def borrowed : Runtime {names := [.pass .reuse]} demand [atom] :=
  share (b := .pass .reuse) base rfl (some 0) (.node (ps := []) rfl .nil)
    (by intro i hi _; cases hi; exact ⟨by decide,rfl⟩)
#guard borrowed.world.rights 0 == none
#guard borrowed.world.frame 0 == some 0

#print axioms moved
#print axioms borrowed
#print axioms acceptSafe
#print axioms build_iff
end AutoRegion.Owned.Tests
