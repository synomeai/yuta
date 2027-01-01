import Yuta.Ownership_Memory_Compile

/-! One fragment for both instruction types. The two list consumers accept a
projection so the external kernel can pass its original lists without copying. -/
namespace Fused.Layout
open Yuta.Memory YutaUsage

abbrev Table (I : Type) := List (List I)

structure Fragment (I : Type) where
  uses : Nat → Bool
  code : Env → Table I → List I × Table I

structure Branch (I : Type) where
  modes : List Grant
  bits : List Bool
  body : Fragment I

variable {I X A : Type}

@[inline] def atom (use : Nat → Bool) (op : Env → I) : Fragment I :=
  Fragment.mk use fun g bs => ([op g],bs)

@[inline] def fn (plain : List Op → List I) (b : Grant) (x : Fragment I) : Fragment I :=
  let use := fun i => x.uses (i+1)
  Fragment.mk use fun g bs =>
    let cs := Frag.captures g use
    let z := x.code (Frag.extend [b] (Frag.compact g use)) bs
    let body := z.1 ++ plain (Frag.cleanup (cs.length + if b.live then 1 else 0))
    (plain (Frag.gather cs 0 ++ [.closure b z.2.length (cs.map Prod.snd)]),z.2 ++ [body])

@[specialize read] def args (read : X → Fragment I) : List X → Env → Table I → List I × Table I
  | [],_,bs => ([],bs)
  | x::xs,g,bs =>
    let z := args read xs g bs
    let v := (read x).code (Frag.shift xs.length g) z.2
    (z.1 ++ v.1,v.2)

-- A call is a constructor whose first stack operand is the closure.
@[inline] def make (read : X → Fragment I) (i : I) (xs : List X) : Fragment I :=
  Fragment.mk (fun j => xs.any fun x => (read x).uses j) fun g bs =>
    let z := args read xs g bs
    (z.1 ++ [i],z.2)

@[inline] def split (plain : List Op → List I) (b c : Grant) (op : I) (x t : Fragment I) : Fragment I :=
  Fragment.mk (fun j => x.uses j || t.uses (j+2)) fun g bs =>
    let z := x.code g bs
    let w := t.code (Frag.extend [b,c] g) z.2
    (z.1 ++ [op] ++ w.1 ++ plain (Frag.cleanup ([b,c].filter Grant.live).length),w.2)

@[inline] def arity (a : Branch I) := (a.modes.filter Grant.live).length

@[specialize plain branch feedCode] def install (plain : List Op → List I) (branch : A → Branch I)
    (k : String) (feedCode : List Op → List I)
    (base : Nat) (table : List (Nat × Nat)) (env : Env) (cs : List (Nat × Grant))
    (use : Nat → Bool) : List (A × Nat) → Table I → Table I
  | [],bs => bs
  | (arm,i)::rest,bs =>
    let a := branch arm
    let n := arity a
    let z := a.body.code (Frag.shift n env) bs
    let feed := Frag.feedFrom k table (Frag.captures env use) n 0 a.modes a.bits
    let block := z.1 ++ feedCode feed ++ plain (Frag.cleanup (n + cs.length))
    install plain branch k feedCode base table env cs use rest (z.2.set (base+i) block)

@[inline] def dispatch (plain : List Op → List I) (branch : A → Branch I)
    (k : String) (feedCode : List Op → List I)
    (elim : List (Nat × Nat) → I) (x : Fragment I) (arms : List A) : Fragment I :=
  let use := fun i => arms.any (fun m => (branch m).body.uses i)
  Fragment.mk (fun i => x.uses i || use i) fun g bs =>
    let cs := Frag.captures g use
    let env := Frag.compact g use
    let table := arms.zipIdx.map fun (m,i) => (bs.length+i,arity (branch m))
    let more := install plain branch k feedCode bs.length table env cs use arms.zipIdx (bs ++ List.replicate arms.length [])
    let z := x.code (Frag.shift cs.length g) more
    (plain (Frag.gather cs 0) ++ z.1 ++ [elim table],z.2)

-- Only the reference kernel requires these field-for-field conversions.
@[inline] def raw (f : Frag) : Fragment Op := ⟨f.uses,f.code⟩
@[inline] def lower (f : Fragment Op) : Frag := ⟨f.uses,f.code⟩
@[inline] def branchOf (m : Frag.Arm) : Branch Op := ⟨m.modes,m.bits,raw m.method⟩

@[simp] theorem lower_raw (x : Frag) : lower (raw x) = x := rfl
@[simp] theorem raw_lower (x : Fragment Op) : raw (lower x) = x := rfl

namespace Raw
def var (i : Nat) := lower (atom (· == i) (fun g => .load (Frag.loc g i)))
def imm := lower (atom (fun _ => false) (fun _ => .unit))
def fn (b : Grant) (x : Frag) := lower (Layout.fn id b (raw x))
def args := Layout.args raw
def make (i : Op) (xs : List Frag) := lower (Layout.make raw i xs)
def call (f : Frag) (xs : List Frag) := make .app (f::xs)
def split (b c : Grant) (x t : Frag) := lower (Layout.split id b c (.split b c) (raw x) (raw t))
def dispatch (k : String) (x : Frag) (arms : List Frag.Arm) :=
  lower (Layout.dispatch id branchOf k id (.elim k) (raw x) arms)

@[csimp] theorem var_eq : Frag.var = var := by rfl
@[csimp] theorem imm_eq : Frag.imm = imm := by rfl

@[csimp] theorem fn_eq : Frag.fn = fn := by
  funext b x
  unfold Frag.fn fn Layout.fn
  simp only [lower,raw,id_eq,Frag.mk.injEq,true_and]
  funext g bs
  simp [Frag.fresh,bind,pure,StateT.bind,StateT.pure,get,modify,getThe,modifyGet,
    MonadStateOf.get,MonadStateOf.modifyGet,StateT.get,StateT.modifyGet]
  cases x.code _ bs
  rfl

@[csimp] theorem args_eq : Frag.args = args := by
  funext xs g bs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Frag.args,bind,pure,StateT.bind,StateT.pure,ih,args,Layout.args,raw] at *
    cases Layout.args raw xs g bs
    cases x.code _ _
    rfl

@[csimp] theorem make_eq : Frag.make = make := by
  funext i xs
  unfold Frag.make make Layout.make
  simp only [lower,raw,Frag.mk.injEq,true_and,args_eq]
  funext g bs
  simp [bind,pure,StateT.bind,StateT.pure]
  unfold args
  cases Layout.args raw xs g bs
  rfl

@[csimp] theorem call_eq : Frag.call = call := by
  funext f xs
  unfold Frag.call call make Layout.make
  simp only [lower,raw,Frag.mk.injEq,List.any_cons,true_and,args_eq]
  funext g bs
  simp [bind,pure,StateT.bind,StateT.pure,args,Layout.args,raw]
  cases Layout.args raw xs g bs
  cases f.code _ _
  rfl

@[csimp] theorem split_eq : Frag.split = split := by
  funext b c x t
  unfold Frag.split split Layout.split
  simp only [lower,raw,id_eq,Frag.mk.injEq,true_and]
  funext g bs
  simp [bind,pure,StateT.bind,StateT.pure]
  cases x.code g bs
  simp only
  cases t.code _ _
  rfl

theorem install_eq (k base table env cs use arms bs) :
    Frag.install k base table env cs use arms bs =
      ((),install id branchOf k id base table env cs use arms bs) := by
  induction arms generalizing bs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk a i =>
      simp only [Frag.install,install,bind,StateT.bind,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet]
      simp only [arity,branchOf,raw,Frag.arity]
      cases a.method.code (Frag.shift (a.modes.filter Grant.live).length env) bs
      simp [pure,ih,Frag.feed,Frag.arity]

@[csimp] theorem dispatch_eq : Frag.dispatch = dispatch := by
  funext k x arms
  unfold Frag.dispatch dispatch Layout.dispatch
  simp only [lower,branchOf,raw,id_eq,Frag.mk.injEq,true_and]
  funext g bs
  simp [bind,pure,StateT.bind,StateT.pure,get,modify,getThe,modifyGet,MonadStateOf.get,
    MonadStateOf.modifyGet,StateT.get,StateT.modifyGet,install_eq,Frag.arity,arity]
  cases x.code _ _
  rfl

end Raw
end Fused.Layout
