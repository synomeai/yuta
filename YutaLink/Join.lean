import YutaLink.Case

namespace ModuleBoundary.Join
open YutaCore YutaUsage YutaCore.Case ModuleBoundary.Case
variable {t : Family.Table} {h : Header t} {M : Motive h}

structure Port (t : Family.Table) where
  header : Header t
  ok : ∀ j : Slot header, WellFormed (scope header j).ctx ∧ ValidCtx (scope header j).ctx

def port (e : Elim h M) : Port t :=
  ⟨h,fun j => ⟨(e.arm j).checked.typed.context,(e.arm j).checked.context⟩⟩

def Port.atSlot (p : Port t) (j : Slot p.header) : Interface :=
  ⟨_,(scope p.header j).ctx,(p.ok j).1,(p.ok j).2⟩

structure Edge (p q : Port t) (j : Slot p.header) where
  dest : Slot q.header
  send : Component (p.atSlot j) (q.atSlot dest)

abbrev Switch (p q : Port t) := (j : Slot p.header) → Edge p q j

variable {p q r : Port t} {I : Interface}

-- Total rows give coverage. One budget check covers captures and payload together.
def build (fuel : Nat) (p q : Port t)
    (rows : (j : Slot p.header) → Nat × List (Term (p.atSlot j).n)) :
    YutaLink.Result (Switch p q) :=
  YutaLink.collect (F := Edge p q) fun j => do
    let (k,args) := rows j
    if hk : k < (Family.decl q.header.family).constructors.length then
      let d : Slot q.header := ⟨k,hk⟩
      if len : args.reverse.length = (q.atSlot d).n then
        let f ← certify fuel (p.atSlot j) (q.atSlot d)
          (fun i => args.reverse.get (i.cast len.symm))
        return ⟨d,f⟩
      throw .image
    throw (.missing k)

def compose (f : Switch p q) (g : Switch q r) : Switch p r := fun j =>
  let b := g (f j).dest
  ⟨b.dest,chain (f j).send b.send⟩

structure Input (I : Interface) (p : Port t) where
  slot : Slot p.header
  frame : Component I (p.atSlot slot)

def enter {e : Elim h M} (a : Call I e) : Input I (port e) := ⟨a.slot,a.frame⟩
def exitAt (e : Elim h M) (a : Input I (port e)) : Call I e := ⟨a.slot,a.frame⟩

def move (a : Input I p) (f : Switch p q) : Input I q :=
  ⟨(f a.slot).dest,chain a.frame (f a.slot).send⟩

theorem stages (a : Input I p) (f : Switch p q) (g : Switch q r) :
    move (move a f) g = move a (compose f g) := by
  simp only [move,compose,associative]

theorem rebind {e : Elim h M} {J : Interface} (u : Component J I) (a : Input I p)
    (f : Switch p (port e)) :
    (exitAt e (move a f)).rebind u =
      exitAt e (move (I := J) (p := p) ⟨a.slot,chain u a.frame⟩ f) := by
  simp only [exitAt,move,Call.rebind,associative]
  rfl

theorem safe (e : Elim h M) (a : Input I p) (f : Switch p (port e)) :
    let c := exitAt e (move a f)
    Accepted I.ctx c.body c.output c.plan ∧
      ∀ i, (modes I.ctx i).live = false → c.plan.reads i = false :=
  ⟨Call.preserve _,Call.noLeak _⟩

def shape (p : Port t) (j : Slot p.header) :=
  Family.target (tag p.header j) (scope p.header j).input

def Preserves (f : Switch p q) : Prop :=
  ∀ j, Family.SameType (shape p j) ((shape q (f j).dest).subst (f j).send.term)

def checkShape (fuel : Nat) (f : Switch p q) : YutaLink.Result (PLift (Preserves f)) := do
  let proofs ← YutaLink.collect (F := fun j => PLift (Family.SameType (shape p j)
    ((shape q (f j).dest).subst (f j).send.term))) fun j =>
      (YutaCheck.Family.compare fuel (shape p j)
        ((shape q (f j).dest).subst (f j).send.term)).mapError fun
          | .core cause => .checker cause
          | _ => .image
  return ⟨fun j => (proofs j).down⟩

def Input.target (a : Input I p) := (shape p a.slot).subst a.frame.term

private theorem twice (x : Family.Target t n) (u : Sub n m) (v : Sub m k) :
    (x.subst u).subst v = x.subst (sub v ∘ u) := by
  simp only [Family.Target.subst,Function.comp_def,sub_sub]

theorem stable {f : Switch p q} (ok : Preserves f) (a : Input I p) :
    Family.SameType a.target (move a f).target := by
  have u := (ok a.slot).substitute a.frame.term
  erw [twice (shape q (f a.slot).dest) (f a.slot).send.term a.frame.term] at u
  exact u

theorem target_call {e : Elim h M} (a : Call I e) :
    (enter a).target = a.input :=
  Family.target_subst (tag h a.slot) (scope h a.slot).input a.frame.term

theorem comp_preserves {f : Switch p q} {g : Switch q r}
    (hf : Preserves f) (hg : Preserves g) : Preserves (compose f g) := by
  intro j
  have u := (hg (f j).dest).substitute (f j).send.term
  erw [twice (shape r (g (f j).dest).dest) (g (f j).dest).send.term (f j).send.term] at u
  suffices ∀ {n} {x y z : Family.Target t n},
      Family.SameType x y → Family.SameType y z → Family.SameType x z from
    this (hf j) u
  intro n x y z a b
  cases a with
  | intro l m =>
    cases b with
    | intro v w => exact .intro (fun i => (l i).trans (v i)) (fun i => (m i).trans (w i))

end ModuleBoundary.Join
