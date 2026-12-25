import research.CSZ.OriginGrades

namespace UsageTrace
open YutaCore YutaUsage
variable {n m k : Nat}
abbrev Word (n : Nat) := List (Fin n × Bool)
abbrev Wiring (n m : Nat) := Fin n → Word m
def mask (b : Bool) (w : Word n) : Word n := w.map fun e => (e.1,b && e.2)
def plug (s : Wiring n m) (w : Word n) := w.flatMap fun e => mask e.2 (s e.1)
def unit (i : Fin n) : Word n := [(i,true)]

theorem app (s : Wiring n m) (u v : Word n) :
    plug s (u++v) = plug s u ++ plug s v := List.flatMap_append
theorem masked (s : Wiring n m) (b : Bool) (u : Word n) :
    plug s (mask b u) = mask b (plug s u) := by
  induction u with
  | nil => rfl
  | cons e w ih =>
    simp only [plug,mask,List.map_cons,List.flatMap_cons,List.map_append,List.map_map,
      Function.comp_def,Bool.and_assoc] at *
    rw [ih]
theorem assoc (s : Wiring n m) (t : Wiring m k) (w : Word n) :
    plug t (plug s w) = plug (plug t ∘ s) w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change plug t (mask e.2 (s e.1) ++ plug s w) = _
    rw [app,masked,ih]; rfl
theorem left (s : Wiring n m) (i : Fin n) : plug s (unit i) = s i := by
  simp [plug,unit,mask]
theorem right (w : Word n) : plug unit w = w := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e with | mk i b => cases b <;> exact congrArg (List.cons _) ih

def visible (w : Word n) := (w.filter Prod.snd).map Prod.fst
theorem erasePlug (s : Wiring n m) (w : Word n) :
    visible (plug s w) = (visible w).flatMap (visible ∘ s) := by
  have aux (b : Bool) (v : Word m) :
      visible (mask b v) = if b then visible v else [] := by
    cases b <;> simp [visible,mask,List.filter_map,Function.comp_def]
  induction w with
  | nil => rfl
  | cons e w ih =>
    have cat (x y : Word m) : visible (x++y) = visible x ++ visible y := by
      simp [visible,List.filter_append]
    change visible (mask e.2 (s e.1) ++ plug s w) = _
    rw [cat,aux,ih]
    cases h : e.2 <;> simp [visible,h,Function.comp_def]

def weight (b : Bool) : D := if b then 1 else pair 1 0 (by decide)
def record : Word n → Demand n
  | [] => fun _ => 0
  | e::w => fun i => weight e.2 * basis e.1 i + record w i

theorem singleton (j : Fin n) : record (unit j) = basis j := by
  funext i
  simp only [unit,record,weight,ite_true,Rig.om]
  rw [Rig.ac,Rig.za]

theorem concat (v w : Word n) :
    record (v++w) = fun i => record v i + record w i := by
  induction v with
  | nil => simp [record,Rig.za]
  | cons e v ih => simp only [List.cons_append,record,ih,Rig.aa]

theorem scale (b : Bool) (w : Word n) :
    record (mask b w) = fun i => weight b * record w i := by
  have prod (x y : Bool) : weight (x && y) = weight x * weight y := by
    cases x <;> cases y <;> apply Grade.ext <;> intro i <;>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  induction w with
  | nil => funext i; exact (Rig.mc _ _ |>.trans (Rig.zm _)).symm
  | cons e w ih =>
    change record ((e.1,b && e.2)::mask b w) = _
    simp only [record,ih,prod,Rig.ma,Rig.dist]

def matrix (s : Wiring n m) : Mat D m n := fun i j => record (s j) i
theorem exact (s : Wiring n m) (w : Word n) :
    record (plug s w) = act (matrix s) (record w) := by
  induction w with
  | nil =>
    funext i
    simp only [plug,List.flatMap_nil,record,act]
    exact (show total (fun j => matrix s i j * 0) = 0 by
      simp only [show ∀ a : D, a * 0 = 0 from fun a => (Rig.mc _ _).trans (Rig.zm _),totalZero]).symm
  | cons e w ih =>
    change record (mask e.2 (s e.1) ++ plug s w) = _
    rw [concat,scale,ih,record,act_add,act_scale,act_basis]
    rfl

theorem compose (s : Wiring n m) (t : Wiring m k) :
    matrix (plug t ∘ s) = YutaUsage.mul (matrix t) (matrix s) := by
  funext i j
  exact congrFun (exact t (s j)) i
end UsageTrace

namespace UsageTrace
open YutaCore YutaUsage OriginGrades
variable {n : Nat}

def logical (w : Word n) (i : Fin n) := (w.map Prod.fst).count i
def actual (w : Word n) (i : Fin n) := (visible w).count i

theorem counted (w : Word n) (i : Fin n) :
    (record w i).get 0 = cap (logical w i) ∧
    (record w i).get 1 = cap (actual w i) ∧ actual w i ≤ logical w i := by
  induction w with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons e w ih =>
    obtain ⟨j,b⟩ := e
    have l : logical ((j,b)::w) i = logical w i + if j = i then 1 else 0 := by
      simp [logical,List.count_cons]
    have r : actual ((j,b)::w) i = actual w i + if b && decide (j = i) then 1 else 0 := by
      cases b <;> simp [actual,visible,List.count_cons]
    rw [l,r,capAdd,capAdd,← ih.1,← ih.2.1]
    have le := ih.2.2
    by_cases eq : j = i
    · subst j
      cases b <;> simp only [record,basis,ite_true,decide_true,Bool.and_true,
        Bool.false_eq_true,ite_false] <;> rw [Rig.mc _ (1 : D),Rig.om,Rig.ac]
      · exact ⟨rfl,rfl,by omega⟩
      · exact ⟨rfl,rfl,by omega⟩
    · have ne := Ne.symm eq
      simp only [record,basis,eq,ne,ite_false,decide_false,Bool.and_false,
        Bool.false_eq_true,Nat.add_zero]
      rw [Rig.mc _ (0 : D),Rig.zm,Rig.za]
      exact ⟨((Rig.ac _ 0).trans (Rig.za _)).symm,((Rig.ac _ 0).trans (Rig.za _)).symm,le⟩

theorem counts (w : Word n) (i : Fin n) :
    record w i = count (logical w i) (actual w i) (counted w i).2.2 := by
  apply Grade.ext
  intro c
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  · exact (counted w i).1
  · exact (counted w i).2.1

theorem linear (w : Word n) (i : Fin n) :
    (Fits (.pass .linear) (record w i) ↔ logical w i = 1 ∧ actual w i = 1) ∧
    (Fits (.pass .erased) (record w i) ↔ logical w i = 1 ∧ actual w i = 0) := by
  rw [counts]
  exact exactCount _ _ _
end UsageTrace
