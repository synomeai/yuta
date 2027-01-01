import research.CoGeneration.Usage

namespace CoGeneration.Simultaneous.Examples
open Wiring

-- A generated telescope n : Nat, xs : Vec n.
def numbers := ext nil (N nil)
def variableN : Tm numbers .top (N numbers) (fun d => d.2) (zero _) :=
  .top (.num .empty)
def variableType : Ty numbers (fun d => .vec d.2) := .vec variableN
def vectors := ext numbers (fun d => .vec d.2)
def context : Con vectors := .snoc variableType
def xs : Tm vectors .top (fun z => .vec z.1.2) (fun z => z.2) (zero _) := .top variableType

def env (n : Nat) (l : Vector Bool n) : vectors.Env := ⟨⟨(),n⟩,l⟩

def producer := Raw.seq (.request 0 (.lit 1)) (.len .top)
def gen : Tm vectors producer (N _) (fun z => z.1.2) (fun _ => [0]) :=
  .spend (.ask 0 (.lit context 1)) (.len xs)

def localWorld := ext vectors (N vectors)
def n : Tm localWorld .top (N _) (fun z => z.2) (zero _) := .top gen.typeOf
def consumer := Raw.seq (.request 1 .top) (.fill .top)
def useN : Tm localWorld consumer (fun z => .vec z.2)
    (fun z => Vector.replicate z.2 true) (fun z => List.replicate z.2 1) :=
  by simpa only [consumer,zero,List.append_nil,List.nil_append] using Tm.spend (.ask 1 n) (.fill n)

def link : Link vectors localWorld (fun z => ⟨z,z.1.2⟩) (fun _ => [0]) :=
  .push gen (.stop (.snoc gen.typeOf))

def program := Raw.bind producer consumer
def demand (k : Nat) := 0 :: List.replicate k 1
def generated : Tm vectors program (fun z => .vec z.1.2)
    (fun z => Vector.replicate z.1.2 true) (fun z => demand z.1.2) :=
  link.subst useN

/-- Both the dependent type and its resource plan refer to the same
number read through the shared link. -/
theorem threshold (k : Nat) (h : Stock) :
    Wiring.fits (demand k) h ↔ 1 ≤ h 0 ∧ k ≤ h 1 := by
  unfold Wiring.fits
  simp only [Usage.counts,demand,List.count_cons,List.count_replicate]
  constructor
  · intro p
    exact ⟨by simpa using p 0, by simpa using p 1⟩
  · rintro ⟨a,b⟩ j
    by_cases x : j = 0
    · subst j; simpa
    by_cases y : j = 1
    · subst j; simpa
    simp [Ne.symm x,Ne.symm y]

theorem exactRun (k : Nat) (l : Vector Bool k) (h : Stock) :
    execute program (vectors.read (env k l)) h =
      some (.vec (List.replicate k true),rest h (demand k)) ↔ 1 ≤ h 0 ∧ k ≤ h 1 := by
  rw [← threshold]
  simp only [execute,generated.sound (env k l),pack]
  change (if fitsB (demand k) h then some (Value.vec (List.replicate k true),rest h (demand k))
          else none) = _ ↔ _
  rw [← allIff]
  split <;> simp_all

/-- Two uses of a producer incur one request when shared and two after inlining. -/
def twice := Raw.bind producer (.add .top .top)
def copied := Raw.add producer producer

theorem different (k : Nat) (l : Vector Bool k) :
    run twice (vectors.read (env k l)) = some (.num (k+k),[0]) ∧
    run copied (vectors.read (env k l)) = some (.num (k+k),[0,0]) :=
  ⟨(Tm.bind gen (.add n n)).sound (env k l), (Tm.add gen gen).sound (env k l)⟩

theorem noConstant :
    ¬ ∃ f : Trace, ∀ k, Wiring.fits f = Wiring.fits (demand k) := by
  rintro ⟨f,h⟩
  have e := (h 0).symm.trans (h 1)
  let z : Stock := fun i => if i = 0 then 1 else 0
  have a : Wiring.fits (demand 0) z := (threshold ..).mpr (by decide)
  have b : Wiring.fits (demand 1) z := (Iff.of_eq (congrFun e z)).mp a
  exact (by decide : ¬ 1 ≤ z 1) ((threshold ..).mp b).2

/-- The type index sees the resulting number, not the cost of deriving
it. A type alone cannot predict the demand of its inhabitants. -/
theorem typeGap :
    run (.fill (.len .top)) (vectors.read (env 0 #v[])) = some (.vec [],[]) ∧
    run (.fill producer) (vectors.read (env 0 #v[])) = some (.vec [],[0]) := by
  exact ⟨(Tm.fill (Tm.len xs)).sound (env 0 #v[]),(Tm.fill gen).sound (env 0 #v[])⟩

/-- The second producer depends on the first and is used twice through
its bound vector. Composition preserves the shared prefix even at n=0. -/
def nextWorld := ext localWorld (fun d => .vec d.2)
def second : Link localWorld nextWorld (fun d => ⟨d,Vector.replicate d.2 true⟩)
    (fun d => List.replicate d.2 1 ++ []) := Link.push useN (.stop (.snoc useN.typeOf))

def consumer2 := Raw.add (.len .top) (.len .top)
def useTwice : Tm nextWorld consumer2 (N _) (fun d => Nat.add d.1.2 d.1.2) (zero _) :=
  .add (.len (.top useN.typeOf)) (.len (.top useN.typeOf))

theorem dag (k : Nat) (l : Vector Bool k) :
    run (.bind producer (.bind consumer consumer2)) (vectors.read (env k l)) =
      some (.num (k+k),demand k) := by
  have h := ((link.compose second).val.subst useTwice).sound (env k l)
  rw [(link.compose second).property] at h
  simp only [zero,List.append_nil] at h
  exact h

/-- A type-only occurrence has no runtime demand here. Evaluating the
same term in a strict let still pays the prefix, even if ignored. -/
theorem erasedIndex (k : Nat) (l : Vector Bool k) :
    Nonempty (Ty vectors (fun z => .vec z.1.2)) ∧
    run .top (vectors.read (env k l)) = some (.vec l.toList,[]) ∧
    run (.bind producer (.wk .top)) (vectors.read (env k l)) = some (.vec l.toList,[0]) :=
  ⟨⟨.vec gen⟩,xs.sound (env k l),(Tm.bind gen (.wk gen.typeOf xs)).sound (env k l)⟩

end CoGeneration.Simultaneous.Examples
