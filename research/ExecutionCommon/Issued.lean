import Fragment
import PaidCode
import WalkEmit

/-! Emit instructions carrying their own after-action. The plain fragment
in the refinement theorems lives in Prop and is never constructed by emit. -/
namespace LocalRelease.Issued
open UK2 UK3 OneContext Param Yuta.Memory PaidCode
open YutaUsage (Grant)

abbrev Store := List Code
abbrev Block := Fused.Layout.Fragment Instr
abbrev Arm := Fused.Layout.Branch Instr

def strip (bs : Store) : Blocks := bs.map (List.map Instr.op)
def plain (os : List Op) : Code := os.map fun op => ⟨op,.keep⟩
@[simp] theorem plain_eq (os) : (plain os).map Instr.op = os := by
  simp [plain,List.map_map,Function.comp_def]

def run (x : Block) : Image :=
  let z := x.code [] []
  ⟨z.1,z.2⟩

def Sim (x : Block) (y : Frag) : Prop :=
  x.uses = y.uses ∧ ∀ g bs, y.code g (strip bs) =
    ((x.code g bs).1.map Instr.op,strip (x.code g bs).2)

variable {x t : Block} {y u : Frag}

theorem program (h : Sim x y) : erase (run x) = y.program := by
  unfold Frag.program
  rw [StateT.run,← show strip [] = [] from rfl,h.2]
  rfl

open Fused

@[inline] def atom (use : Nat → Bool) (op : Yuta.Memory.Env → Op) : Block :=
  Fused.Layout.atom use fun g => ⟨op g,.keep⟩

def fn := Fused.Layout.fn plain
def args := Fused.Layout.args (I := Instr) id
def make := Fused.Layout.make (I := Instr) id
def split (b c : Grant) (a : After) := Fused.Layout.split plain b c ⟨.split b c,a⟩

theorem fn_ok (b) (h : Sim x y) : Sim (fn b x) (Frag.fn b y) := by
  rw [Layout.Raw.fn_eq]
  obtain ⟨e,h⟩ := h
  constructor
  · simp [fn,Layout.Raw.fn,Layout.fn,Layout.lower,Layout.raw,e]
  intro g bs
  simp [fn,Layout.Raw.fn,Layout.fn,Layout.lower,Layout.raw,e,h]
  simp [strip]

theorem split_ok (b c a) (l : Sim x y) (r : Sim t u) :
    Sim (split b c a x t) (Frag.split b c y u) := by
  rw [Layout.Raw.split_eq]
  constructor
  · simp [split,Layout.Raw.split,Layout.split,Layout.lower,Layout.raw,l.1,r.1]
  intro g bs
  simp [split,Layout.Raw.split,Layout.split,Layout.lower,Layout.raw,l.2,r.2]

variable {xs : List Block} {ys : List Frag}
inductive InSync {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : InSync R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : R x y → InSync R xs ys → InSync R (x::xs) (y::ys)

theorem InSync.length_eq {α β} {R : α → β → Prop} {xs ys} (h : InSync R xs ys) :
    xs.length = ys.length := by induction h <;> simp_all


theorem args_ok (h : InSync Sim xs ys) (g bs) :
    Frag.args ys g (strip bs) = ((args xs g bs).1.map Instr.op,strip (args xs g bs).2) := by
  rw [Layout.Raw.args_eq]
  unfold args Layout.Raw.args
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp [Layout.args,ih,a.2,← h.length_eq,Layout.raw] at *

theorem uses_ok (h : InSync Sim xs ys) (i) :
    xs.any (·.uses i) = ys.any (·.uses i) := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.any_cons,a.1,ih]

theorem make_ok (i) (h : InSync Sim xs ys) :
    Sim (make i xs) (Frag.make i.op ys) := by
  refine ⟨funext (uses_ok h),?_⟩
  intro g bs
  have e := args_ok h g bs
  rw [Layout.Raw.args_eq] at e
  rw [Layout.Raw.make_eq]
  simp [make,Layout.Raw.make,Layout.make,Layout.Raw.args,args,Layout.lower,Layout.raw] at e ⊢
  rw [e]

theorem call_ok (a) (f : Sim x y) (h : InSync Sim xs ys) :
    Sim (make ⟨.app,a⟩ (x::xs)) (Frag.call y ys) := by
  rw [Layout.Raw.call_eq,Layout.Raw.call,← Layout.Raw.make_eq]
  exact make_ok ⟨.app,a⟩ (.cons f h)

def arity := Layout.arity (I := Instr)

def auto (a : After) (op : Op) : Instr :=
  ⟨op,match op with | .elim .. => a | _ => .keep⟩

def install (k : String) (a : After) := Layout.install plain id k (List.map (auto a))

def dispatch (k : String) (a : After) :=
  Layout.dispatch plain id k (List.map (auto a)) (fun table => ⟨.elim k table,a⟩)

inductive ArmSim : Arm → Frag.Arm → Prop
  | mk {ms : List Grant} {bits : List Bool} {l : Block} {r : Frag} :
      Sim l r → ArmSim ⟨ms,bits,l⟩ ⟨ms,bits,r⟩

variable {as : List Arm} {ds : List Frag.Arm}

theorem install_ok (h : InSync ArmSim as ds) (k a base table env cs use n bs) :
    Layout.install id Layout.branchOf k id base table env cs use (ds.zipIdx n) (strip bs) =
      strip (install k a base table env cs use (as.zipIdx n) bs) := by
  induction h generalizing n bs with
  | nil => rfl
  | cons arm tail ih =>
    cases arm with
    | mk sim =>
      simp only [List.zipIdx_cons,install,Layout.install,id_eq,Layout.branchOf,Layout.raw,sim.2]
      erw [← ih]
      simp [strip,Layout.arity,auto,List.map_set,Function.comp_def]

theorem table_ok (h : InSync ArmSim as ds) (base n : Nat) :
    (ds.zipIdx n).map (fun (m,i) => (base+i,Frag.arity m)) =
      (as.zipIdx n).map (fun (m,i) => (base+i,arity m)) := by
  induction h generalizing n with
  | nil => rfl
  | cons arm _ ih => cases arm; simp only [List.zipIdx_cons,List.map_cons,ih]; rfl

theorem dispatch_ok (k a) (subj : Sim x y) (h : InSync ArmSim as ds) :
    Sim (dispatch k a x as) (Frag.dispatch k y ds) := by
  have use : (fun i => ds.any fun m => m.method.uses i) =
      (fun i => as.any fun m => m.body.uses i) := by
    funext i
    induction h with
    | nil => rfl
    | cons arm _ ih =>
      cases arm with
      | mk sim => simp only [List.any_cons,sim.1,ih]
  rw [Layout.Raw.dispatch_eq]
  constructor
  · funext i; simp only [dispatch,Layout.dispatch,Layout.Raw.dispatch,Layout.lower,Layout.branchOf,Layout.raw,id_eq,subj.1,congrFun use i]
  intro g bs
  have len : (strip bs).length = bs.length := by simp [strip]
  have add : strip bs ++ List.replicate ds.length [] = strip (bs ++ List.replicate as.length []) := by
    simp [strip,h.length_eq]
  have tbl := table_ok h bs.length 0
  simp only [dispatch,Layout.Raw.dispatch,Layout.dispatch,Layout.lower,Layout.branchOf,Layout.raw,id_eq,use,
    len,arity,Frag.arity,Layout.arity,add] at tbl ⊢
  simp only [tbl,List.map_append,plain_eq,List.map_cons,List.map_nil]
  erw [install_ok h k a,subj.2]
  rfl

-- The same indexed split as ResourceAlgebra, now with actions in each job.
abbrev Plan := ResourceAlgebra.Scheduled Block Image
abbrev Plan.body (p : Plan) := p.frag

def single (b : Block) : Plan := ⟨b,fun _ => [run b]⟩

def jobs := ResourceAlgebra.scatter ResourceAlgebra.Scheduled.lanes (P := Plan) ⟨[],[]⟩

def build (op : Op) (ms : List Grant) (ps : List Plan) : Plan :=
  let b := make ⟨op,.keep⟩ (ps.map Plan.body)
  ⟨b,ResourceAlgebra.divide (fun _ => run b) jobs ms ps⟩

open ResourceAlgebra (Piece)
def Matches (q : Plan) (p : Piece) :=
  Sim q.body p.frag ∧ ∀ n, (q.lanes n).map erase = p.lanes n

theorem lane_eq (y : Frag) : ResourceAlgebra.lane [y] = y.program := by
  simp [ResourceAlgebra.lane,Frag.args,Frag.program,StateT.run,bind,pure,StateT.bind,StateT.pure,Frag.shift]
  cases y.code [] []; rfl

theorem single_ok (h : Sim x y) : Matches (single x) (ResourceAlgebra.single y) := by
  exact ⟨h,fun _ => congrArg (fun p => [p]) ((program h).trans (lane_eq y).symm)⟩

variable {ps : List Plan} {qs : List Piece}

theorem bodies (h : InSync Matches ps qs) :
    InSync Sim (ps.map Plan.body) (qs.map Piece.frag) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.1 ih

theorem jobs_ok (h : InSync Matches ps qs) (ms : List Grant) (n : Nat) :
    (jobs n ms ps).map erase = ResourceAlgebra.children n ms qs := by
  unfold jobs ResourceAlgebra.children
  induction ms generalizing ps qs with
  | nil => rfl
  | cons m ms ih =>
    cases e : m.live
    · simp only [ResourceAlgebra.scatter,e,Bool.false_eq_true,↓reduceIte,List.map_cons,ih h]; rfl
    · cases h with
      | nil => simp [ResourceAlgebra.scatter,e]
      | cons a h => simp only [ResourceAlgebra.scatter,e,↓reduceIte,List.map_append,a.2,ih h]

theorem build_ok (op ms) (h : InSync Matches ps qs) :
    Matches (build op ms ps)
      (ResourceAlgebra.build (Frag.make op (qs.map Piece.frag)) ms qs) := by
  have b := make_ok ⟨op,.keep⟩ (bodies h)
  refine ⟨b,?_⟩
  intro n
  cases n with
  | zero => exact (single_ok b).2 0
  | succ n =>
    cases ms with
    | nil => exact (single_ok b).2 0
    | cons m ms => exact jobs_ok h (m::ms) n


-- A lane has its own store. Advancing another lane cannot change its
-- release actions, including those reached by a jump into a closure.
section
variable {I : Type} [DecidableEq I] {len : I → Nat}
abbrev Pool (ι : Type) := ι → Option PaidCode.State

def start (p : Image) : PaidCode.State := ⟨⟨0,[]⟩,[],p.entry⟩

def turn (p : I → Image) (pool : Pool I) (j : I) : Pool I :=
  fun i => if j = i then (pool i).bind (fun s => PaidCode.run (p i).blocks s 1) else pool i

def drive (p : I → Image) (ids : List I) :=
  ids.foldl (turn p) (fun i => some (start (p i)))

private theorem more (bs s n) :
    ((PaidCode.run bs s 1).bind fun q => PaidCode.run bs q n) = PaidCode.run bs s (n+1) := by
  cases s with
  | mk m stack code =>
    cases code with
    | nil => cases n <;> rfl
    | cons inst tail =>
      simp only [PaidCode.run,bind,Option.bind]
      cases PaidCode.step bs ⟨m,stack,inst::tail⟩ inst tail <;> rfl

theorem localTime (p : I → Image) (w : List (Weave.Event len)) (i : I) :
    drive p (w.map Sigma.fst) i =
      PaidCode.run (p i).blocks (start (p i)) (Weave.project i w).length := by
  suffices ∀ pool : Pool I, (w.map Sigma.fst).foldl (turn p) pool i =
      (pool i).bind (fun s => PaidCode.run (p i).blocks s (Weave.project i w).length) from
    this (fun j => some (start (p j)))
  induction w with
  | nil => intro pool; cases h : pool i <;> simp [Weave.project,h,PaidCode.run]
  | cons e w ih =>
    intro pool
    rw [List.map_cons,List.foldl_cons,ih]
    by_cases eq : e.1 = i
    · simp [turn,eq,Weave.project,Option.bind_assoc,more]
    · simp [turn,eq,Weave.project]

theorem interleave (p : I → Image) {u v : List (Weave.Event len)}
    (h : Weave.Linear u) (k : Weave.Linear v) :
    drive p (u.map Sigma.fst) = drive p (v.map Sigma.fst) := by
  funext i
  rw [localTime,localTime,h i,k i]

#print axioms interleave
end

end LocalRelease.Issued
