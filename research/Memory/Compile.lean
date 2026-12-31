import research.Memory.Machine

/-! Compositional erasure. A fragment records its free runtime variables
and emits code when their stack locations become known. Block numbers
are reserved before emitting recursive arms. -/
namespace Yuta.Memory
abbrev Blocks := List (List Op)
abbrev Emit := StateM Blocks (List Op)
abbrev Env := List (Option (Nat × YutaUsage.Grant))

structure Frag where
  uses : Nat → Bool
  code : Env → Emit

namespace Frag

def shift (n : Nat) (g : Env) : Env :=
  g.map (Option.map fun (i,m) => (i+n,m))

def loc (g : Env) (i : Nat) := ((g[i]?.join).getD (g.length,.index)).1

def var (i : Nat) : Frag := ⟨(· == i),fun g => pure [.load (loc g i)]⟩
def imm : Frag := ⟨fun _ => false,fun _ => pure [.unit]⟩

def fresh (ops : List Op) : StateM Blocks Nat := do
  let n := (← get).length
  modify (· ++ [ops])
  return n

def cleanup (n : Nat) := List.replicate n (Op.drop 1)

def positions (ms : List YutaUsage.Grant) : Env :=
  ms.zipIdx.map fun (m,i) => if m.live then some (((ms.take i).filter YutaUsage.Grant.live).length,m) else none

def extend (ms : List YutaUsage.Grant) (g : Env) : Env :=
  (positions ms).reverse ++ shift (ms.filter YutaUsage.Grant.live).length g

def captures (g : Env) (use : Nat → Bool) :=
  g.zipIdx.filterMap fun (o,i) => if use i then o else none

def compact (g : Env) (use : Nat → Bool) : Env :=
  g.zipIdx.map fun (o,i) => if use i then
    o.map fun (_,m) => ((captures (g.take i) use).length,m) else none

def gather (cs : List (Nat × YutaUsage.Grant)) (offset : Nat) : List Op :=
  cs.reverse.zipIdx.flatMap fun ((i,m),j) => [.load (i+offset+j),.bind m]

def fn (m : YutaUsage.Grant) (t : Frag) : Frag :=
  let use := fun i => t.uses (i+1)
  ⟨use,fun g => do
    let cs := captures g use
    let body ← t.code (extend [m] (compact g use))
    let id ← fresh (body ++ cleanup (cs.length + if m.live then 1 else 0))
    return gather cs 0 ++ [.closure m id (cs.map Prod.snd)]⟩

def args : List Frag → Env → Emit
  | [],_ => pure []
  | x::xs,g => do
    let rest ← args xs g
    return rest ++ (← x.code (shift xs.length g))

def call (f : Frag) (xs : List Frag) : Frag :=
  ⟨fun i => f.uses i || xs.any (·.uses i),fun g => do
    return (← args xs g) ++ (← f.code (shift xs.length g)) ++ [.app]⟩

def make (op : Op) (xs : List Frag) : Frag :=
  ⟨fun i => xs.any (·.uses i),fun g => do return (← args xs g) ++ [op]⟩

def split (b c : YutaUsage.Grant) (x t : Frag) : Frag :=
  ⟨fun i => x.uses i || t.uses (i+2),fun g => do
    return (← x.code g) ++ [.split b c] ++ (← t.code (extend [b,c] g)) ++
      cleanup ([b,c].filter YutaUsage.Grant.live).length⟩

structure Arm where
  modes : List YutaUsage.Grant
  bits : List Bool
  method : Frag

def arity (a : Arm) := (a.modes.filter YutaUsage.Grant.live).length

-- The method sits above the fields. Each call returns the next method.
-- A linear recursive field is passed only to the recursive invocation.
def feedFrom (k : String) (table : List (Nat × Nat)) (cs : List (Nat × YutaUsage.Grant))
    (total : Nat) : Nat → List YutaUsage.Grant → List Bool → List Op
  | i,m::ms,r::rs =>
    let first := if !m.live then (if r then [Op.app,.app] else [.app]) else
      let direct := if r && m.runtime == .once then [Op.app] else [.load (i+1),.swap,.app]
      if !r then direct else
        direct ++ gather cs (total+1) ++ [.load (i+1+cs.length),.elim k table,.swap,.app]
    first ++ feedFrom k table cs total (if m.live then i+1 else i) ms rs
  | _,_,_ => []

def feed (k : String) (table : List (Nat × Nat)) (cs : List (Nat × YutaUsage.Grant))
    (a : Arm) : List Op :=
  feedFrom k table cs (arity a) 0 a.modes a.bits

def install (k : String) (base : Nat) (table : List (Nat × Nat)) (env : Env)
    (cs : List (Nat × YutaUsage.Grant)) (use : Nat → Bool) : List (Arm × Nat) → StateM Blocks Unit
  | [] => pure ()
  | (a,i)::rest => do
    let body ← a.method.code (shift (arity a) env)
    let block := body ++ feed k table (captures env use) a ++ cleanup (arity a + cs.length)
    modify (·.set (base+i) block)
    install k base table env cs use rest

def dispatch (k : String) (x : Frag) (arms : List Arm) : Frag :=
  let use := fun i => arms.any (fun a => a.method.uses i)
  ⟨fun i => x.uses i || use i,fun g => do
    let cs := captures g use
    let env := compact g use
    let base := (← get).length
    let table := arms.zipIdx.map fun (a,i) => (base+i,arity a)
    modify (· ++ List.replicate arms.length [])
    install k base table env cs use arms.zipIdx
    -- Gather before the subject so its fields are immediately above the captures.
    let subject' ← x.code (shift cs.length g)
    return gather cs 0 ++ subject' ++ [.elim k table]⟩

def program (x : Frag) : Program :=
  let (ops,blocks) := (x.code []).run []
  ⟨ops,blocks⟩
end Frag
end Yuta.Memory

namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission
mutual
inductive Erase (d : Column) : Ctx → Expr → Frag → Prop where
  | var : Erase d g (.var i) (.var i)
  | univ : Erase d g (.univ l) .imm
  | fam : Erase d g (.fam k xs) .imm
  | pi : Erase d g (.pi k b a t) .imm
  | sigma : Erase d g (.sigma b c a t) .imm
  | lam : Erase d (⟨b,d.view.act a⟩::g) t e → Erase d g (.lam k b a t) (.fn b e)
  | app : Types d.sig g (d.view.act f) ty → Join ty (.pi k b a t) →
      Erase d g f z → EraseArgs d g [b] [x] es → Erase d g (.app f x) (.call z es)
  | pack : Join (d.view.act a) (.sigma b c l r) → EraseArgs d g [b,c] [x,y] es →
      Erase d g (.pack a x y) (.make (.pack b c) es)
  | split : Types d.sig g (d.view.act x) ty → Join ty (.sigma b c a e) →
      Erase d g x z → Erase d (⟨c,e⟩::⟨b,a⟩::g) t w →
      Erase d g (.split x m t) (.split b c z w)
  | intro : d.sig.find k = some f → f.shape.rows[j]? = some r →
      EraseArgs d g ((r.fields.map (Field.binding k)).map Binder.mode) xs es →
      Erase d g (.intro k j xs) (.make (.intro k j ((r.fields.map (Field.binding k)).map Binder.mode)) es)
  | elim {p : Routes} {bs : List Expr} {methods : List Frag.Arm} : d.sig.find k = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Erase d g x z → EraseArms d g k (f.shape.rows.zipIdx.zip (p.zip bs)) methods →
      Erase d g (.elim k p m bs x) (.dispatch k z methods)
inductive EraseArgs (d : Column) : Ctx → List YutaUsage.Grant → List Expr → List Frag → Prop where
  | nil : EraseArgs d g [] [] []
  | skip : b.live = false → EraseArgs d g bs xs es → EraseArgs d g (b::bs) (x::xs) es
  | keep : b.live = true → Erase d g x e → EraseArgs d g bs xs es →
      EraseArgs d g (b::bs) (x::xs) (e::es)
inductive EraseArms (d : Column) : Ctx → String → Cases → List Frag.Arm → Prop where
  | empty : EraseArms d g k [] []
  | cons : Erase d g t e → EraseArms d g k rest es →
      EraseArms d g k (((r,j),bits,t)::rest)
        (⟨(r.fields.map (Field.binding k)).map Binder.mode,bits,e⟩::es)
end

def Compiles (d : Sig) (t : Expr) (p : Program) :=
  ∃ e, Erase (flat d) [] t e ∧ p = e.program

open YutaUsage (Q Fits rank)

-- A saturated bill need not be minimal. Zero and one, in contrast,
-- decide the presence of the variable in the emitted fragment.
def Tracks (q : Q) (b : Bool) := (q = 0 → b = false) ∧ (q = 1 → b = true)
def Mask (u : Uses) (f : Nat → Bool) := ∀ i, Tracks ((u i).get 1) (f i)
def anyArg (es : List Frag) (i : Nat) := es.any (·.uses i)
def anyArm (es : List Frag.Arm) (i : Nat) := es.any (·.method.uses i)

theorem Tracks.add {p q x y} (l : Tracks p x) (r : Tracks q y) :
    Tracks (p+q) (x || y) := by
  cases p <;> cases q <;> cases x <;> cases y <;> revert l r <;>
    unfold Tracks <;> decide

theorem weightMask (b : YutaUsage.Grant) (q : Q) (x : Bool) (p : b.live = true → Tracks q x) :
    Tracks (b.weight.get 1 * q) (b.live && x) := by
  rw [YutaUsage.Grant.runtime_eq]
  unfold YutaUsage.Grant.live at *
  revert p; cases b.runtime <;> cases q <;> cases x <;> unfold Tracks <;> decide

def BranchMask (ps : Bills) (es : List Frag.Arm) :=
  ∀ i, ((∀ p ∈ ps, (p.2 i).get 1 = 0) → anyArm es i = false) ∧
       ((∃ p ∈ ps, (p.2 i).get 1 = 1) → anyArm es i = true)

theorem BranchMask.cons {ps es ms u} {a : Frag.Arm} (h : Mask u a.method.uses)
    (r : BranchMask ps es) : BranchMask ((ms,u)::ps) (a::es) := by
  intro i
  constructor
  · intro z
    have k := (r i).1 (fun p m => z p (.tail _ m))
    unfold anyArm at *
    rw [List.any_cons,k,(h i).1 (z _ (.head _))]
    rfl
  · rintro ⟨p,m,j⟩
    rcases List.mem_cons.mp m with rfl|m
    · simp [anyArm,(h i).2 j]
    · have k := (r i).2 ⟨p,m,j⟩
      unfold anyArm at *
      rw [List.any_cons,k,Bool.or_true]

theorem BranchMask.bill {ps es u} (h : BranchMask ps es) (b : Bill ps u) :
    Mask u (anyArm es) := by
  intro i
  constructor
  · intro z
    apply (h i).1
    intro p m
    have eq := b.pays m i 1
    rw [z] at eq
    have y := eq (by decide)
    simp only [show rank 0 = 0 from rfl,Nat.mul_zero,Nat.add_zero] at y
    generalize (p.2 i).get 1 = q at *
    cases q <;> first | rfl | contradiction
  · intro j
    obtain ⟨⟨p,m⟩,eq⟩ := (b i 1).2 j
    exact (h i).2 ⟨p,m,eq⟩

theorem erases {d : Column} (closed : d.slots = []) {g t u} (h : Spends d g t u) :
    ∃ e, Erase d g t e ∧ Mask u e.uses := by
  induction h using Spends.rec
    (motive_2 := fun g ms xs u _ => ∃ es, EraseArgs d g ms xs es ∧ Mask u (anyArg es))
    (motive_3 := fun g _ k cs ps _ => ∃ es, EraseArms d g k cs es ∧ BranchMask ps es) with
  | @var g i b found =>
    refine ⟨_,.var,fun j => ?_⟩
    change Tracks ((if i == j then (1 : YutaUsage.D) else 0).get 1) (j == i)
    by_cases z : i = j
    · subst j; simp; exact ⟨(fun e => by cases e),fun _ => rfl⟩
    · rw [show (j == i) = false by simp [Ne.symm z]]; simp [z]; exact ⟨fun _ => rfl,fun e => by cases e⟩
  | global mem _ => simp [closed] at mem
  | univ => exact ⟨_,.univ,fun _ => ⟨fun _ => rfl,fun e => by cases e⟩⟩
  | pi => exact ⟨_,.pi,fun _ => ⟨fun _ => rfl,fun e => by cases e⟩⟩
  | sigma => exact ⟨_,.sigma,fun _ => ⟨fun _ => rfl,fun e => by cases e⟩⟩
  | fam => exact ⟨_,.fam,fun _ => ⟨fun _ => rfl,fun e => by cases e⟩⟩
  | lam _ _ _ ih => obtain ⟨_,e,m⟩ := ih; exact ⟨_,.lam e,fun i => m (i+1)⟩
  | app j v _ _ l r =>
    obtain ⟨_,e,m⟩ := l; obtain ⟨_,f,n⟩ := r
    exact ⟨_,.app j v e f,fun i => (m i).add (n i)⟩
  | pack v _ ih => obtain ⟨_,e,m⟩ := ih; exact ⟨_,.pack v e,m⟩
  | split j v _ _ _ _ l r =>
    obtain ⟨_,e,m⟩ := l; obtain ⟨_,f,n⟩ := r
    exact ⟨_,.split j v e f,fun i => (m i).add (n (i+2))⟩
  | intro j v _ ih => obtain ⟨_,e,m⟩ := ih; exact ⟨_,.intro j v e,m⟩
  | elim j p b _ _ bill l r =>
    obtain ⟨_,e,m⟩ := l; obtain ⟨_,f,n⟩ := r
    exact ⟨_,.elim j p b e f,fun i => (m i).add (n.bill bill i)⟩
  | nil => exact ⟨_,.nil,fun _ => ⟨fun _ => rfl,fun e => by cases e⟩⟩
  | @cons _ _ u _ _ _ b _ _ ih rest =>
    obtain ⟨_,es,n⟩ := rest
    cases live : b.live with
    | false =>
      refine ⟨_,.skip live es,fun i => ?_⟩
      have z := weightMask b ((u i).get 1) false (by simp [live])
      rw [live] at z
      exact z.add (n i)
    | true =>
      have c : b.consumes = true := by rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
      obtain ⟨x,e,m⟩ := ih c
      refine ⟨_,.keep live e es,fun i => ?_⟩
      have z := weightMask b ((u i).get 1) (x.uses i) (fun _ => m i)
      rw [live,Bool.true_and] at z
      exact z.add (n i)
  | empty => exact ⟨_,.empty,by simp [BranchMask,anyArm]⟩
  | branch _ _ _ l r =>
    obtain ⟨_,e,m⟩ := l; obtain ⟨_,f,n⟩ := r
    exact ⟨_,.cons e f,.cons m n⟩

theorem compiled {D : Fams} {is : List Yuta.Admission.Item} {t a u} (T : Yuta.Admission.Table D)
    (b : Built D is) (w : Whole is) (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p := by
  obtain ⟨_,s,_⟩ := (b.safe T ok .refl).2.2
  rw [wholeCtx w] at s
  obtain ⟨e,h,_⟩ := erases (by simp [flat,T.closed]) s
  exact ⟨_,e,h,rfl⟩

end Yuta.Memory
