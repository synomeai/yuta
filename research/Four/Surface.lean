import research.Four.Basic
import Yuta.Surface.Search

namespace Yuta.Four
open Surface Yuta.Term
open Yuta.Admission (Fams Log)

def record : {D : Fams} → Log D → List (Yuta.Typing.Decl × List Nat)
  | _,.nil => []
  | _,.push old f need _ => (f,need)::record old

def replay : List (Yuta.Typing.Decl × List Nat) → Fams
  | [] => {sig := {}}
  | (f,need)::xs => (replay xs).push f need

theorem replay_record {D : Fams} (h : Log D) : replay (record h) = D := by
  induction h with
  | nil => rfl
  | push old f need _ ih => simp only [record,replay,ih]

def storeItem (i : Yuta.Admission.Item) := (i.mode,i.ty,i.body)
def readItem (x : YutaUsage.Grant × Expr × Option Expr) : Yuta.Admission.Item :=
  ⟨x.1,x.2.1,x.2.2⟩
def bareKernel (k : Kernel) := (k.fams,k.module.items)

def code (k : Kernel) := (record k.log,k.module.items.map storeItem)

theorem code_faithful {k l : Kernel} (h : code k = code l) :
    bareKernel k = bareKernel l := by
  obtain ⟨d,m⟩ := Prod.mk.inj h
  have eq := congrArg replay d
  rw [replay_record,replay_record] at eq
  have items := congrArg (List.map readItem) m
  have re : readItem ∘ storeItem = id := rfl
  simp only [List.map_map,re,List.map_id] at items
  exact Prod.ext eq items

/-- The entire family table, including sharing requirements, and the
declaration list determine the scope used by the four kernel operations. -/
theorem scope_eq {k l : Kernel} (same : bareKernel k = bareKernel l) :
    k.module.scope = l.module.scope := by
  rw [k.module.eq,l.module.eq]
  exact congrArg Yuta.Admission.scope (congrArg Prod.snd same)

def RecoverRun (p : Builder) (key : String) :=
  ∃ read : Fams × List Yuta.Admission.Item → Err String,
    ∀ a (c : CheckedWorld p a), read (bareKernel c.world.env.kernel) = c.run key []

def RecoverName (p : Builder) (key : String) :=
  ∃ read : Fams × List Yuta.Admission.Item → Expr,
    ∀ a (c : CheckedWorld p a), read (bareKernel c.world.env.kernel) =
      c.world.env.kernel.look key 0

/-- A pair of approved inputs refutes both recovery claims, without
assuming that failure of a bounded search proves non-existence. -/
def ambiguity? (p : Builder) (a b : List Surface.Spec) (key : String) :
    Option (Reread.Shown (¬ RecoverName p key ∧ ¬ RecoverRun p key)) := do
  let .ok x := Surface.certify p a | none
  let .ok y := Surface.certify p b | none
  let c := release x
  let d := release y
  let k := c.world.env.kernel
  let l := d.world.env.kernel
  let ⟨h⟩ ← Reread.same? (code k) (code l)
  let ⟨ne⟩ ← Reread.sure ((k.look key 0 == l.look key 0) = false)
  match s : c.run key [], t : d.run key [] with
  | .ok u,.ok v =>
    let ⟨diff⟩ ← Reread.sure (u ≠ v)
    some ⟨by
      have eq := code_faithful h
      constructor
      · rintro ⟨read,all⟩
        have n := (all a c).symm.trans ((congrArg read eq).trans (all b d))
        exact (beq_eq_false_iff_ne.mp ne) n
      · rintro ⟨read,all⟩
        have n := (all a c).symm.trans ((congrArg read eq).trans (all b d))
        exact diff (Except.ok.inj (s.symm.trans (n.trans t)))⟩
  | _,_ => none

/-- At a fixed name, the zero-depth lookup already determines its lookup
under every binder. Neither the original spelling of locals nor a full
copy of the name table is needed for this observation. -/
theorem lookup_iff (k l : Kernel) (key : String) :
    k.look key 0 = l.look key 0 ↔ ∀ n, k.look key n = l.look key n := by
  refine ⟨?_,fun h => h 0⟩
  unfold Kernel.look
  cases k.level.get? key <;> cases l.level.get? key <;> simp

/-- Every answer, regardless of search order or proposer, can be replayed
by the same public certification boundary. -/
theorem generated {p : Builder} {all : List Surface.Spec} (answer : Surface.Filled p all) :
    ∃ checked, Surface.certify p answer.program = .ok checked ∧
      checked.val.core = answer.checked.world := by
  obtain ⟨b,h,e⟩ := answer.checked.valid
  obtain ⟨r,k,s⟩ := (certify_iff _ _ _).mpr h
  exact ⟨r,k,by rw [s,e]⟩
end Yuta.Four
