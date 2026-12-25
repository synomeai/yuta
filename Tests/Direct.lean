import YutaRun.Direct

namespace Tests.Direct
open YutaCore YutaUsage YutaRun YutaRun.Direct
open YutaRun.Binary (lin)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def natD : Decl := ⟨⟨false,[[],[.child]]⟩,rfl⟩
def listD : Decl := ⟨⟨true,[[],[.param,.child]]⟩,rfl⟩
def treeD : Decl := ⟨⟨true,[[.param],[.child,.child]]⟩,rfl⟩
#guard !(check ⟨false,[]⟩).isOk
#guard !(check ⟨false,[[.child]]⟩).isOk
#guard !(check ⟨false,[[],[.param]]⟩).isOk

def z : Tag natD := ⟨0,by decide⟩
def s : Tag natD := ⟨1,by decide⟩
def nilTag : Tag listD := ⟨0,by decide⟩
def consTag : Tag listD := ⟨1,by decide⟩
def leaf : Tag treeD := ⟨0,by decide⟩
def fork : Tag treeD := ⟨1,by decide⟩

def ns := top natD []
def ls := top listD []
def ts := top treeD []

def numeral : Nat → Term 3
  | 0 => ns.make z (.univ 0) []
  | k+1 => ns.make s (.univ 0) [numeral k]

def number : Nat → Value
  | 0 => node natD z []
  | k+1 => node natD s [number k]

theorem numberBuilt (k : Nat) : Built natD (fun _ => False) (number k) := by
  induction k with
  | zero => exact .make z [] rfl (by simp) (by simp)
  | succ k ih =>
    refine .make s [number k] rfl ?_ ?_
    · change ∀ x, (Field.param,x) ∈ [(Field.child,number k)] → _
      simp
    · intro x hx
      change (Field.child,x) ∈ [(Field.child,number k)] at hx
      simp at hx
      exact hx.symm ▸ ih

-- One polymorphic term for two payloads, no special syntax for list/tree.
def two (d : Decl) (o : Ops d 3) (body : Ops d 6 → Term 6 → Term 6 → Term 6 → Term 6) :
    Term 3 :=
  .lam .many .index (.univ 0) (.lam .many lin (.var 0) (.lam .once lin (.var 1)
    (body o.up.up.up (.var 2) (.var 1) (.var 0))))

def twoTy (o : Ops d 3) : Term 3 :=
  .pi .many .index (.univ 0) (.pi .many lin (.var 0) (.pi .once lin (.var 1)
    (o.up.up.up.ty (.var 2))))

def listTerm := two listD ls fun o a x y =>
  o.make consTag a [x,o.make consTag a [y,o.make nilTag a []]]

def treeTerm := two treeD ts fun o a x y =>
  o.make fork a [o.make leaf a [x],o.make leaf a [y]]

def x := Value.atom .left 17
def y := Value.atom .right 22

def runTwo (d : Decl) (h : width [d] = 3) (term ty : Term 3) : E Value := do
  let p ← compile 64 [d] (h.symm ▸ term) (h.symm ▸ ty)
  let f ← p.run 1
  eval 64 [f,x,y] (.app (.app (.app (.slot 0) .absent) (.slot 1)) (.slot 2))

def runNat (k : Nat) : E Value := do
  let p ← compile 128 [natD] (numeral k) (ns.ty (.univ 0))
  p.run 128

example : runNat 3 = .ok (number 3) := rfl
example : runTwo listD rfl listTerm (twoTy ls) =
    .ok (node listD consTag [x,node listD consTag [y,node listD nilTag []]]) := rfl
example : runTwo treeD rfl treeTerm (twoTy ts) =
    .ok (node treeD fork [node treeD leaf [x],node treeD leaf [y]]) := rfl

def rejection (g : Ctx n) (t a : Term n) : Option YutaCheck.Issue :=
  match YutaCheck.check 64 g t a with
  | .ok _ => none
  | .error e => some e

-- A and B are distinct type variables even though both values are lists.
def types := Ctx.bind (.bind (scope [listD]) .index (.univ 0)) .index (.univ 0)
def wrongParam : Term 6 :=
  let o := ls.up.up.up
  o.make consTag (.var 2) [.var 0,o.make nilTag (.var 1) []]
#guard rejection (.bind types lin (.var 1)) wrongParam (ls.up.up.up.ty (.var 2)) ==
  some (.rejected .mismatch)

-- Same declaration twice, same constructor numbers, different heads.
def newer := top natD [natD]
def older := ns.weaken (ds := [natD]) natD
#guard rejection (scope [natD,natD])
    (newer.make s (.univ 0) [older.make z (.univ 0) []])
    (newer.ty (.univ 0)) == some (.rejected .mismatch)
#guard (compile 64 [natD,natD] (older.make s (.univ 0) [older.make z (.univ 0) []])
    (older.ty (.univ 0))).isOk

-- Repeated use of the same subtree and loss of the other one.
def treeCtx := Ctx.bind (scope [treeD]) .index (.univ 0)
def treeA := ts.up.ty (.var 0)
def children := Ctx.bind (.bind treeCtx lin treeA) lin (wk treeA)
def branch (l r : Term 6) := ts.up.up.up.make fork (.var 2) [l,r]
#guard rejection children (branch (.var 1) (.var 0)) (wk (wk treeA)) == none
#guard rejection children (branch (.var 0) (.var 0)) (wk (wk treeA)) ==
  some (.rejected .budget)

-- A partial constructor already owns its first child.
def partialFork := ts.up.up.make fork (.var 1) [.var 0]
def partialTy (k : Calls) := Term.pi k lin (wk treeA) (wk (wk treeA))
#guard rejection (.bind treeCtx lin treeA) partialFork (partialTy .once) == none
#guard rejection (.bind treeCtx lin treeA) partialFork (partialTy .many) ==
  some (.rejected .mismatch)
#guard !(YutaCheck.context 64 (.bind treeCtx (.pass .reuse) treeA)).isOk
#guard !(YutaCheck.check 64 (.bind treeCtx (.pass .erased) treeA)
    partialFork (partialTy .once)).isOk

-- Opacity alone cannot certify an external value. A live atom in an
-- abstract Nat slot passes the machine's slot test but has no constructor.
example : Meaning.live x = true ∧ ¬ Built natD (fun _ => True) x := by
  refine ⟨rfl,?_⟩
  intro h
  unfold x at h
  cases h

-- Eliminate one layer with VM probes. The unused branch is a trap.
-- This checks the calling convention, not a source-level fold.
def probe (v : Value) (l r : Code) :=
  eval 16 [v] (.app (.app (.slot 0) (.lam false l)) (.lam false r))

def trap := Code.slot 100
def both := Code.lam true (.lam true (.pair (.slot 1) (.slot 0)))
example : probe (number 2) trap (.lam true (.slot 0)) = .ok (number 1) := rfl
example : probe (number 0) .absent trap = .ok .absent := rfl
example : probe (node listD consTag [x,node listD nilTag []]) trap both =
    .ok (.pair x (node listD nilTag [])) := rfl
example : probe (node treeD fork [node treeD leaf [x],node treeD leaf [y]]) trap both =
    .ok (.pair (node treeD leaf [x]) (node treeD leaf [y])) := rfl

def one : Program [natD] (numeral 1) (ns.ty (.univ 0)) :=
  match h : compile 32 [natD] (numeral 1) (ns.ty (.univ 0)) with
  | .ok p => p
  | .error _ => by contradiction

theorem certifiedOne :
    ∃ v, Built natD (fun _ => False) v ∧ ∃ fuel, ∀ k ≥ fuel, one.run k = .ok v := by
  let zeroPlan := applyFields (.var (ns.ctor z)) []
  let zeroCode := Code.app (.slot (ns.ctor z).val) .absent
  have hz : Meaning.Runs (frame [natD]) zeroCode (number 0) :=
    construct (installed natD [] z) .nil rfl
  refine one.built (op := .var (ns.ctor s)) (ps := [zeroPlan]) (cs := [zeroCode])
    rfl rfl rfl (installed natD [] s) (.cons hz rfl .nil) rfl ?_ ?_
  · change ∀ v, (Field.param,v) ∈ [(Field.child,number 0)] → _
    simp
  · intro v hv
    change (Field.child,v) ∈ [(Field.child,number 0)] at hv
    simp at hv
    exact hv.symm ▸ numberBuilt 0

end Tests.Direct
