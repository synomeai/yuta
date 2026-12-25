import YutaLang.Equation

namespace B64C
open YutaLang YutaLang.Rows

-- Flat unary Count expressions after substitution of the induction hypothesis.
-- false d means d, true d means k + d, where the child capacity is k+1.
structure Form where
  variablePart : Bool
  offset : Nat
  deriving DecidableEq, Repr

def Form.atK (x : Form) (k : Nat) := if x.variablePart then k + x.offset else x.offset

theorem twoPoints (x y : Form) :
    (∀ k, x.atK k = y.atK k) ↔ x.atK 0 = y.atK 0 ∧ x.atK 1 = y.atK 1 := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rcases x with ⟨_|_,a⟩ <;> rcases y with ⟨_|_,b⟩ <;>
      simp [Form.atK] <;> omega

def zero : Form := ⟨false,0⟩

-- k encodes capacity k+1. Only behavior on states satisfying the IH matters.
abbrev Reading := Fin 4 → Nat
def goal (k : Nat) : Reading := fun i => [0,k,0,k+1][i.val]'i.isLt
def next : Fin 4 → Form := fun i => [zero,⟨true,1⟩,zero,⟨true,2⟩][i.val]'i.isLt

theorem nextAt (k : Nat) (i : Fin 4) : (next i).atK k = goal (k+1) i := by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

theorem threeCapacities (read : Nat → Reading) (step : Fin 4 → Form)
    (law : ∀ k, read k = goal k → ∀ i, read (k+1) i = (step i).atK k) :
    (∀ k, read k = goal k) ↔ read 0 = goal 0 ∧ read 1 = goal 1 ∧ read 2 = goal 2 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  rintro ⟨a,b,c⟩
  have eq (i : Fin 4) : ∀ k, (step i).atK k = (next i).atK k := by
    apply (twoPoints _ _).mpr
    exact ⟨(law 0 a i).symm.trans ((congrFun b i).trans (nextAt 0 i).symm),
           (law 1 b i).symm.trans ((congrFun c i).trans (nextAt 1 i).symm)⟩
  intro k
  induction k with
  | zero => exact a
  | succ k ih => exact funext fun i => (law k ih i).trans ((eq i k).trans (nextAt k i))

def normalize : Nat → Node → E Form
  | 0,_ => throw "Count depth exhausted"
  | _+1,.call "Z" [] | _+1,.call "#i" [] | _+1,.call "#b" [] => pure zero
  | _+1,.call "#j" [] => pure ⟨true,0⟩
  | _+1,.call "#e" [] => pure ⟨true,1⟩
  | n+1,.call "S" [a] => do
    let v ← normalize n a
    return { v with offset := v.offset+1 }
  | _,_ => throw "unsupported Count expression"

-- Denotation on a child satisfying (i,j,b,e) = (0,k,0,k+1).
inductive Denotes (k : Nat) : Node → Nat → Prop where
  | z : Denotes k (.call "Z" []) 0
  | i : Denotes k (.call "#i" []) 0
  | j : Denotes k (.call "#j" []) k
  | b : Denotes k (.call "#b" []) 0
  | e : Denotes k (.call "#e" []) (k+1)
  | succ {x n} : Denotes k x n → Denotes k (.call "S" [x]) (n+1)

theorem normalizeSound {fuel : Nat} {t : Node} {v : Form}
    (ok : normalize fuel t = .ok v) (k : Nat) : Denotes k t (v.atK k) := by
  induction fuel generalizing t v with
  | zero => simp [normalize] at ok
  | succ n ih =>
    unfold normalize at ok
    split at ok
    · cases ok
    · cases ok; exact .z
    · cases ok; exact .i
    · cases ok; exact .b
    · cases ok; exact .j
    · cases ok; exact .e
    · rename_i x heq
      cases Nat.succ.inj heq
      cases h : normalize n x with
      | error err => rw [h] at ok; cases ok
      | ok w =>
        rw [h] at ok
        cases ok
        have eq : ({w with offset := w.offset+1} : Form).atK k = w.atK k + 1 := by
          cases w with | mk flag val => cases flag <;> rfl
        rw [eq]
        exact .succ (ih h)
    · contradiction

def validate (op : Equation.Op) (t : Node) (want : List Form) : E Unit := do
  let (.ok (.call "Ring" [i,j,b,e,_,_,_],false),_) := (op t).run 65536
    | throw "expected a single open Ring result"
  for (label,x,y) in ["i","j","b","e"].zip ([i,j,b,e].zip want) do
    let v ← normalize 256 x
    unless v = y do throw s!"{label} mismatch: {repr v}, expected {repr y}"

def sym (s : String) : Node := .call s []

def verify (src : String) : E String := do
  let f ← parseRows src
  let project ← elaborate 256 f
  let cs := project.constructions
  let fam := fun s => key f.spec project.families (sym s)
  let cap ← fam "Capacity"
  let st ← fam "State"
  let num ← fam "Count"
  unless cap.root.ctors == ["One","More"] && num.root.ctors == ["Z","S"] &&
      st.root.ctors == ["Ring"] do throw "unexpected constructors"
  for a in [cap,num] do
    unless a.root.envelope.isNone && a.root.decl.shape.rows == [[],[.child]] do
      throw "expected unary recursion"
  for j in List.finRange st.root.decl.shape.rows.length do
    let fields ← st.fields j
    unless fields.length == 7 && fields.take 4 == [num,num,num,num] do
      throw "expected four counters"
  let some c := cs.find? (·.name == "init") | throw "missing init"
  unless c.dom == cap && c.cod == st && c.dependencies.isEmpty do
    throw "expected direct Capacity to State fold"
  let base ← Equation.foldClause c [] 0
  let step ← Equation.foldClause c [] 1
  let ih := Node.call "Ring" (["#i","#j","#b","#e","#q","#w","#h"].map sym)
  (validate base (sym "One") [zero,zero,zero,⟨false,1⟩]).mapError ("One/" ++ ·)
  (validate step (.call "More" [ih]) [zero,⟨true,1⟩,zero,⟨true,2⟩]).mapError ("More/" ++ ·)
  return "init: One and More checked, four counters each"

end B64C

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected Ring.yuta")
  IO.println (← IO.ofExcept (B64C.verify (← IO.FS.readFile path)))
