import Yuta.Kernel.ContextMap
import Yuta.Kernel.Judgment
import Yuta.Kernel.Scope
import Yuta.Kernel.NormalForm
import Yuta.Kernel.SigAction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term

def LocalRow (key : String) (row : Row) :=
  (∀ s, tel s (row.fields.map (Field.binding key)) = row.fields.map (Field.binding key)) ∧
  (∀ s a, a ∈ row.result → run (raises s row.fields.length) a = a) ∧
  ∀ bits m b, branchScope key row bits m = .ok b → ∀ s j,
    ∃ b', branchScope key row bits (run s m) = .ok b' ∧
      run s (b.expected key j row m) = b'.expected key j row (run s m)

structure Signature (d : Env) : Prop where
  globals : ∀ e i, (e,i) ∈ d.globals.zipIdx → ∀ s, run s e.binding.ty = e.binding.ty
  indices : ∀ key f, family d key = .ok f → ∀ s,
    tel s (f.indices.map Binder.index) = f.indices.map Binder.index
  motive : ∀ key f, family d key = .ok f → ∀ s l, run s (motiveTy key f l) = motiveTy key f l
  rows : ∀ key f, family d key = .ok f → ∀ row ∈ f.rows, LocalRow key row

def Maps (d : Env) := ContextMap (TypesWith Listed (asSig d))

def transformCases (s : Sub) (cs : Cases) : Cases :=
  cs.map fun x => (x.1,x.2.1,run s x.2.2)

theorem transformZip (s : Sub) (rs : List (Row × Nat)) (p : Routes) (bs : List Expr) :
    transformCases s (rs.zip (p.zip bs)) = rs.zip (p.zip (bs.map (run s))) := by
  rw [List.zip_map_right,List.zip_map_right]
  rfl

inductive CasePar : Cases → Cases → Prop where
  | nil : CasePar [] []
  | cons : Par a b → CasePar xs ys → CasePar ((z,r,a)::xs) ((z,r,b)::ys)

theorem zipPar {xs ys} (h : Pars xs ys) (rs : List (Row × Nat)) (p : Routes) :
    CasePar (rs.zip (p.zip xs)) (rs.zip (p.zip ys)) := by
  induction xs generalizing ys rs p with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      cases rs <;> cases p <;> try exact .nil
      exact .cons a (ih b _ _)

theorem localZip {key f} (h : ∀ row ∈ Family.rows f, LocalRow key row)
    (p : Routes) (bs : List Expr) :
    ∀ z ∈ f.rows.zipIdx.zip (p.zip bs), LocalRow key z.1.1 := by
  intro z mem
  exact h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1))

/-- The signature half of an action `(θ,s)` from `d` to `e`. A family listed in
`abs` is a type hole: it has no constructors in `d`, and any family with the
same indices may fill it. The image of a global is needed in every context,
since weakening is itself an instance of the action. -/
structure Sends (d e : Env) (abs : String → Bool) (θ : SigMap) : Prop where
  closed : θ.Closed
  globals : ∀ a i, (a,i) ∈ d.globals.zipIdx → ∀ (s : Sub) h,
    TypesWith Listed (asSig e) h (θ.glob a.name) (run s (θ.act a.binding.ty))
  families : ∀ key f, family d key = .ok f → ∃ f', family e (θ.fam key) = .ok f' ∧
    f'.indices = f.indices.map θ.act ∧
    (if abs key then f.rows = [] else f'.rows = f.rows.map θ.row)

theorem mem_zip_arm {rs : List (Row × Nat)} {p : Routes} {bs : List Expr} {z}
    (h : z ∈ rs.zip (p.zip bs)) : z.2.2 ∈ bs := (List.of_mem_zip (List.of_mem_zip h).2).2

section
variable {d e : Env} {abs : String → Bool} {θ : SigMap}

theorem Sends.unit (sig : Signature d) : Sends d d (fun _ => false) {} := by
  refine ⟨fun _ _ => runGlobal _ _,?_,fun key f h => ⟨f,h,by simp [SigMap.actUnit],by simp [SigMap.rowUnit]⟩⟩
  intro a i mem s h
  rw [SigMap.actUnit,id_eq,sig.globals _ _ mem]
  exact .global (Yuta.Typing.Ordered.listedEntry mem rfl)

theorem Sends.row (w : Sends d e abs θ) {key} {f : Family} {j : Nat} {r : Row}
    (found : family d key = .ok f) (tag : f.rows[j]? = some r) :
    ∃ f', family e (θ.fam key) = .ok f' ∧ f'.rows[j]? = some (θ.row r) := by
  obtain ⟨f',found',_,rows⟩ := w.families key f found
  refine ⟨f',found',?_⟩
  split at rows
  · simp [rows] at tag
  · simp [rows,tag]

end

end Yuta.Metatheory
