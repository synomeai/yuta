import research.GeneratedRows
import Tests.Direct

namespace GeneratedRows.Examples
open YutaCore YutaUsage YutaRun YutaRun.Direct YutaRun.Direct.Elim Tests.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

-- The same call for a nullary family, a unary recursive row, a fork,
-- and a three-constructor declaration with interleaved fields.
def doc : Decl := ⟨⟨true,[[],[.param],[.child,.param,.child]]⟩,rfl⟩
def all (d : Decl) (ds : List Decl) (a : Param d ds) :=
  [Kind.inspect,.fold].all fun k => (generate 96 d ds k a).isOk

#guard all natD [] (.univ 0)
#guard all listD [natD] (.var 5 : Term 6)
#guard all treeD [natD] (.var 5 : Term 6)
#guard all doc [natD] (.var 6 : Term 7)
#guard !(generate 96 doc [natD] .fold (.univ 0)).isOk

def blank : Tag doc := ⟨0,by decide⟩
def textTag : Tag doc := ⟨1,by decide⟩
def joinTag : Tag doc := ⟨2,by decide⟩
def o := top doc [natD]
def aTy : Term 7 := .var 6
def n := ns.weaken doc
def zero := n.make z (.univ 0) []
def one := n.make s (.univ 0) [zero]
def left := o.make blank aTy []
def right := o.make textTag aTy [zero]
def input := o.make joinTag aTy [left,one,right]
def value := node doc joinTag [node doc blank [],number 1,node doc textTag [number 0]]
def swapped := node doc joinTag [node doc textTag [number 0],number 1,node doc blank []]
def pay := derive ((first natD []).weaken doc) (noFields _) 96

def checkRun (k : Kind) : E Value := do
  let b ← generate 96 doc [natD] k aTy
  let p ← produce 96 (task doc [natD] k aTy) pay input
  pipeline p b.table 96

example : checkRun .inspect = .ok value := rfl
example : checkRun .fold = .ok value := rfl

def goal := task doc [natD] .fold aTy

-- The candidate always consumes both results and the payload.
-- Index slots 4 and 1 must remain silent.
def candidate (i j : Fin 12) : Source goal := fun tag => match tag with
  | ⟨0,h⟩ => source goal ⟨0,h⟩
  | ⟨1,h⟩ => source goal ⟨1,h⟩
  | ⟨2,_⟩ => o.up.up.up.up.up.make joinTag (wk (wk (wk (wk (wk aTy)))))
      [.var i,.var 2,.var j]

def wrong : Table goal :=
  match h : prepare 96 goal (candidate 0 3) with
  | .ok tab => tab
  | .error _ => by contradiction

example : ¬ Matches wrong := by
  intro h
  have bad := h joinTag
  contradiction

example : run wrong 96 value = .ok swapped := rfl
example : swapped ≠ value := by
  intro h
  have e := (List.cons.inj (injective h).2).1
  have no := (injective e).1
  contradiction

#guard !(prepare 96 goal (candidate 3 3)).isOk
#guard !(prepare 96 goal (candidate 4 0)).isOk
#guard !(prepare 96 goal (candidate 3 1)).isOk

end GeneratedRows.Examples
