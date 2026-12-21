import K11.H.Buffer

namespace Yuta.K11.H.Buffer.Tests

def direct := include_str "../Examples/Environment/WriteLeft.yuta"
def splitSrc := include_str "../Examples/Environment/WriteSplit.yuta"
def wrong := direct.replace "write(x,data),y" "write(y,data),x"
def duplicate := direct.replace "write(x,data),y" "write(x,data),x"

-- Only the two parser/build shape checks use native_decide.
theorem directOk : Correct (load direct) := recognized _ (by native_decide)
theorem splitOk : Correct (load splitSrc) := recognized _ (by native_decide)
theorem replaceable {n : Nat} (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) :
    run (load direct) r s x y v = run (load splitSrc) r s x y v :=
  exchange directOk splitOk r s x y v

def table : Resolve 3
  | 7 | 70 => some 0
  | 8 => some 1
  | 9 => some 2
  | _ => none

def store : Store 3 := fun i =>
  if i = 0 then ⟨10,[11,12],4,true⟩
  else if i = 1 then ⟨20,[21,22],9,true⟩
  else ⟨30,[31,32],6,false⟩

def left : Lease 3 := ⟨7,0,4⟩
def right : Lease 3 := ⟨8,1,9⟩
def other : Lease 3 := ⟨9,2,6⟩
def inspect (s : Store 3) := [s 0,s 1,s 2]
def result (src : String) := (run (load src) table store left right 99).map inspect

#guard load direct |>.isSome
#guard load splitSrc |>.isSome
#guard result direct == some [⟨99,[11,12],5,true⟩,store 1,store 2]
#guard result splitSrc == result direct
#guard (build duplicate).toOption.isNone
-- A well-typed, linear, but wrong source really targets the second buffer.
#guard (build wrong).toOption.isSome
def badRequest := invoke (load wrong) 7 8 99
#guard badRequest == some ⟨8,99,7⟩
#guard (applyRequest table store badRequest).map inspect ==
  some [store 0,⟨99,[21,22],10,true⟩,store 2]
#guard (result wrong).isNone

-- Re-resolve the request at commit, including a post-build reallocation.
def pending := invoke (load direct) 7 8 99
def rerouted : Resolve 3 := fun h => if h == 7 then some 1 else table h
def recycled : Store 3 := fun i => if i = 0 then ⟨10,[11,12],5,true⟩ else store i

#guard (commit rerouted store left right 99 pending).isNone
#guard (commit table recycled left right 99 pending).isNone
#guard (commit table store left right 99 none).isNone
#guard (commit table store left right 99 (some ⟨9,99,8⟩)).isNone
#guard (commit table store left right 99 (some ⟨7,355,8⟩)).isNone
#guard (commit table store left right 99 (some ⟨7,99,9⟩)).isNone
#guard (run (load direct) table store left left 99).isNone
#guard (run (load direct) table store left ⟨70,0,4⟩ 99).isNone
#guard (run (load direct) table store ⟨7,1,9⟩ left 99).isNone
#guard (run (load direct) table store ⟨100,0,4⟩ right 99).isNone
#guard (run (load direct) table store left ⟨8,1,8⟩ 99).isNone
#guard (run (load direct) table store other right 99).isNone
#guard (run (load direct) table store left other 99).isSome
#guard (run (load direct) table store right left 0).map inspect ==
  some [store 0,⟨0,[21,22],10,true⟩,store 2]

def replayTest : Bool := Id.run do
  let some s := run (load direct) table store left right 99 | return false
  if (commit table s left right 99 pending).isSome then return false
  let some u := run (load splitSrc) table s {left with version := 5} right 255 | return false
  return inspect u == [⟨255,[11,12],6,true⟩,store 1,store 2]
#guard replayTest

def job : Job 3 := ⟨left,right,99⟩
def renewed : Job 3 := ⟨{left with version := 5},right,99⟩
def staged := prepare (load direct) job
#guard (finish none table store staged).isNone
#guard (finish (some job) table store staged).map inspect == result direct
#guard (finish (some job) table store (prepare (load direct) ⟨right,left,99⟩)).isNone
#guard (finish (some job) table store (prepare (load wrong) job)).isNone
-- An old payload alone cannot be distinguished from a new one.
#guard (commit table recycled renewed.left right 99 staged.output).isSome
#guard (finish (some renewed) table recycled staged).isNone
#guard (finish (some renewed) table recycled (prepare (load direct) renewed)).isSome
#guard (uncheckedOutput (load wrong) table store left right 99).map inspect ==
  some [store 0,⟨99,[21,22],10,true⟩,store 2]

#guard (certifiedRun (load direct) directOk table store left right 99).map inspect == result direct
#guard (certifiedRun (load splitSrc) splitOk table store left right 99).map inspect == result direct
#guard (certifiedRun (load splitSrc) splitOk table recycled left right 99).isNone

end Yuta.K11.H.Buffer.Tests
