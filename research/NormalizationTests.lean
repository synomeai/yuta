import research.EnvironmentNormalization

-- The theorems speak about environments and terms the checker really accepts.
namespace Yuta.Metatheory.NormalizationTests
open Yuta.Term Expr YutaUsage

def N := fam "N" []
def zero := intro "N" 0 []
def succ (x : Expr) := intro "N" 1 [x]
def Void := fam "Void" []
def Vec (n : Expr) := fam "Vec" [n]

-- Naturals, an empty family, and vectors whose length is an index.
def env : E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← declareData d "Void" ⟨[],[]⟩
  let d ← declareData d "Vec" ⟨[N],[⟨[],[zero]⟩,
    ⟨[.stored (.index N),.stored ⟨lin,N⟩,.child lin [.var 1]],[succ (.var 2)]⟩]⟩
  d.extend ⟨"two",⟨.pass .reuse,N⟩,.definition (succ (succ zero))⟩

def accepts (q : Request) (t : Expr) : Bool :=
  match env with | .ok d => (q.check d t).isOk | _ => false

#guard match env with | .ok d => (d.audit true).isOk && d.families.length == 3 | _ => false
#guard accepts ⟨[],N⟩ (.global "two")

-- The copy of a number by recursion, and a recursion over indexed vectors.
def copy (x : Expr) := elim "N" [[],[true]] (lam .many .index N N)
  [zero,lam .once .index N (lam .once lin N (succ (.var 0)))] x
#guard accepts ⟨[],N⟩ (copy (succ (succ zero)))
def one := intro "Vec" 1 [zero,succ zero,intro "Vec" 0 []]
#guard accepts ⟨[],Vec (succ zero)⟩ one
def rebuild (x : Expr) := elim "Vec" [[],[false,false,true]]
  (lam .many .index N (lam .many .index (Vec (.var 0)) (Vec (.var 1))))
  [intro "Vec" 0 [],
   lam .once .index N (lam .once lin N (lam .once .index (Vec (.var 1)) (lam .once lin (Vec (.var 2))
     (intro "Vec" 1 [.var 3,.var 2,.var 0]))))] x
#guard accepts ⟨[],Vec (succ zero)⟩ (rebuild one)

-- The empty family is usable as an assumption, but has no closed member.
#guard accepts ⟨[⟨lin,Void⟩],Void⟩ (.var 0)
#guard accepts ⟨[⟨lin,Void⟩],N⟩ (elim "Void" [] (lam .many .index Void N) [] (.var 0))
#guard !accepts ⟨[],Void⟩ zero

#guard match env with | .ok d => ((family d "Void").toOption.map (·.rows.isEmpty)) == some true | _ => false

theorem noVoid {d : Env} {f : Family} {t} (found : family d "Void" = .ok f) (empty : f.rows = []) :
    Request.check ⟨[],Void⟩ d t ≠ .ok () := consistency found empty

#print axioms noVoid
end Yuta.Metatheory.NormalizationTests
