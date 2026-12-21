import K95.Environment
namespace Yuta.K95.BitTree
open K92 K92.Examples

-- A pure branching fragment with arbitrarily many ports. No callback,
-- external operation or effectful initializer is hidden in a port.
inductive Tree where
  | lit (b : Bool)
  | port (i : Nat)
  | ite (c f t : Tree)

def Covered (g : List Bool) : Tree → Prop
  | .lit _ => True
  | .port i => i < g.length
  | .ite c f t => Covered g c ∧ Covered g f ∧ Covered g t

def fill (g : List Bool) : Tree → Tree
  | .lit b => .lit b
  | .port i => .lit (g[i]?.getD false)
  | .ite c f t => .ite (fill g c) (fill g f) (fill g t)

def syntaxOf : Tree → T
  | .lit b => bit b
  | .port i => .v i
  | .ite c f t => .elim 0 false (syntaxOf c) B [syntaxOf f,syntaxOf t]

def code : Tree → IR
  | .lit b => .tag b.toNat []
  | .port i => .v i
  | .ite c f t => .cases false (code c) [(0,code f),(0,code t)]

def val (b : Bool) := Val.tag b.toNat []

theorem source (x : Tree) (g : List Bool) (ok : Covered g x) :
    plug [flag] (g.reverse.map bit) (syntaxOf x) = syntaxOf (fill g x) := by
  induction x with
  | lit b => simp [syntaxOf,fill,plug,substT,walk,bit]
  | port i =>
    change i < g.length at ok
    simp [syntaxOf,fill,plug,substT,walk,bit,List.getElem?_eq_getElem ok,liftT,
      ← List.map_reverse]
  | ite c f t hc hf ht =>
    have a := hc ok.1
    have b := hf ok.2.1
    have d := ht ok.2.2
    unfold plug substT at a b d
    simp only [syntaxOf,fill,plug,substT,walk,flag,B,List.attach_cons,List.attach_nil,
      List.mapIdx_cons,List.mapIdx_nil,List.map_nil,List.map_cons,slots]
    exact (congrArg (fun C => T.elim 0 false C B [_,_]) a).trans
      ((congrArg (fun F => T.elim 0 false _ B [F,_]) b).trans
        (congrArg (fun T' => T.elim 0 false _ B [_,T']) d))

private theorem both (x : Tree) (g : List Bool) (ok : Covered g x) (n : Nat) :
    ∃ r : Result Bool, run n (g.map val) (code x) = r.map val ∧
      run n [] (code (fill g x)) = r.map val := by
  induction x generalizing n with
  | lit b =>
    cases n with
    | zero => exact ⟨.error .budget,rfl,rfl⟩
    | succ n => exact ⟨.ok b,rfl,rfl⟩
  | port i =>
    change i < g.length at ok
    cases n with
    | zero => exact ⟨.error .budget,rfl,rfl⟩
    | succ n =>
      refine ⟨.ok g[i],?_,?_⟩
      · simp only [code,run,K92.get,List.getElem?_map,List.getElem?_eq_getElem ok]
        rfl
      · simp only [code,fill,List.getElem?_eq_getElem ok]
        rfl
  | ite c f t hc hf ht =>
    cases n with
    | zero => exact ⟨.error .budget,rfl,rfl⟩
    | succ n =>
      obtain ⟨z,a,b⟩ := hc ok.1 n
      simp only [code,fill,run,a,b]
      cases z with
      | error err => exact ⟨.error err,rfl,rfl⟩
      | ok v =>
        cases n with
        | zero => exact ⟨.error .budget,rfl,rfl⟩
        | succ k =>
          cases v with
          | false => exact hf ok.2.1 k
          | true => exact ht ok.2.2 k

theorem execution (x : Tree) (g : List Bool) (ok : Covered g x) (n : Nat) :
    run n (g.map val) (code x) = run n [] (code (fill g x)) := by
  obtain ⟨_,a,b⟩ := both x g ok n
  exact a.trans b.symm

end Yuta.K95.BitTree
