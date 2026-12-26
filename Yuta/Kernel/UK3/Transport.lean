import Yuta.Kernel.UK3.Judgment
import Yuta.Kernel.UK3.Scope
import Yuta.Kernel.UK2.Normalization
import Yuta.Kernel.UK3.SigAction
namespace UK3
open UK2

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

def Maps (d : Env) (s : Sub) (g h : Ctx) :=
  ∀ i b, g[i]? = some b → Judges d h (s i) (run s (lift (i+1) b.ty))

def transformCases (s : Sub) (cs : Cases) : Cases :=
  cs.map fun x => (x.1,x.2.1,run s x.2.2)

theorem transformZip (s : Sub) (rs : List (Row × Nat)) (p : Routes) (bs : List Expr) :
    transformCases s (rs.zip (p.zip bs)) = rs.zip (p.zip (bs.map (run s))) := by
  induction rs generalizing p bs with
  | nil => rfl
  | cons x xs ih =>
    cases p <;> cases bs <;> simp [transformCases] at ih ⊢
    exact ih _ _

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
    Judges e h (θ.glob a.name) (run s (θ.act a.binding.ty))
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
  exact .global mem rfl

theorem Sends.row (w : Sends d e abs θ) {key} {f : Family} {j : Nat} {r : Row}
    (found : family d key = .ok f) (tag : f.rows[j]? = some r) :
    ∃ f', family e (θ.fam key) = .ok f' ∧ f'.rows[j]? = some (θ.row r) := by
  obtain ⟨f',found',_,rows⟩ := w.families key f found
  refine ⟨f',found',?_⟩
  split at rows
  · simp [rows] at tag
  · simp [rows,tag]

end

variable {d : Env}

def Ren (s : Sub) (g h : Ctx) :=
  ∀ i b, g[i]? = some b → ∃ j c, h[j]? = some c ∧ s i = .var j ∧
    run s (lift (i+1) b.ty) = lift (j+1) c.ty

theorem wkType (s : Sub) (n : Nat) (a : Expr) :
    run (up s) (lift (n+1) a) = lift 1 (run s (lift n a)) := by
  rw [← lift_add]
  exact runLift s 1 _

theorem renNext {s g h} (w : Ren s g h) (a : Binder) :
    Ren (up s) (a::g) (onBinder s a::h) := by
  intro i b e
  cases i with
  | zero =>
    simp at e
    subst b
    exact ⟨0,_,rfl,rfl,runLift s 1 a.ty⟩
  | succ i =>
    obtain ⟨j,c,jc,eq,ty⟩ := w i b (by simpa using e)
    refine ⟨j+1,c,by simpa using jc,?_,?_⟩
    · simp [up,eq,lift,mapVars]
    · rw [wkType,ty,lift_add]

theorem idRun : run Expr.var = id := by
  have h : Expr.var = plug [] := by funext i; simp [plug]
  rw [h,runPlug,runEmpty]

end UK3
