import Tests.Eliminate
import YutaRun.Handoff

namespace Tests.Handoff
open YutaCore YutaUsage YutaRun YutaRun.Direct YutaRun.Direct.Elim Meaning Tests.Direct Tests.Eliminate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev IsNat := Built natD (fun _ => False)
def natOps := ((top natD []).weaken listD).weaken treeD
def n0 := natOps.make z (.univ 0) []
def n1 := natOps.make s (.univ 0) [n0]
def treeOps := top treeD [listD,natD]
def singleton (x : Term 9) := treeOps.make leaf (.var 8 : Term 9) [x]
def pairTerm := treeOps.make fork (.var 8 : Term 9) [singleton n0,singleton n1]
def natSupply : Supply (frame [treeD,listD,natD]) IsNat :=
  derive (((first natD []).weaken listD).weaken treeD) (noFields _) 32

def made : Producer trees IsNat :=
  match h : produce 64 trees natSupply pairTerm with
  | .ok p => p
  | .error _ => by contradiction

-- Two installations of the same Nat shape have different slots.
def other : Task natD [natD] := .constant .fold (.univ 0) ((top natD [natD]).ty (.univ 0))
#guard !(produce 64 other (noFields _) ((ns.weaken natD).make z (.univ 0) [])).isOk
#guard !(derive (first natD [natD]) (noFields _) 8 (.app (.slot 3) .absent)).isOk
#guard !(produce 64 trees (noFields _) pairTerm).isOk

def tab : Table trees :=
  match h : prepare 64 trees (treeSrc 3 1) with
  | .ok v => v
  | .error _ => by contradiction

inductive Leaves : Value → List Value → Prop where
  | leafCase {a : Value} : IsNat a → Leaves (node treeD leaf [a]) [a]
  | forkCase {x y : Value} : Leaves x as → Leaves y bs → Leaves (node treeD fork [x,y]) (as ++ bs)

def step (s a : Value) := cons a s
def Acts (f : Value) (xs : List Value) :=
  ∃ body cap, f = .closure true body cap ∧
    ∀ s, live s = true → Runs (s::cap) body (xs.foldl step s)
def Ordered (x f : Value) := ∃ xs, Leaves x xs ∧ Acts f xs

theorem staysLive (xs : List Value) (s : Value) (h : live s = true) :
    live (xs.foldl step s) = true := by
  induction xs generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih _ rfl

theorem call {xs f g c a s} (h : Acts f xs) (op : Runs g c f) (arg : Runs g a s)
    (l : live s = true) : Runs g (.app c a) (xs.foldl step s) := by
  obtain ⟨body,cap,rfl,law⟩ := h
  exact .app op arg l (law _ l)

theorem shape {d P} {j : Tag d} {xs} (h : Built d P (node d j xs)) :
    xs.length = (row d j).length ∧ ∀ x, (.param,x) ∈ (row d j).zip xs → P x ∧ live x = true := by
  generalize eq : node d j xs = v at h
  cases h with
  | make i ys len pay _ =>
    obtain ⟨rfl,rfl⟩ := injective eq
    exact ⟨len,pay⟩

theorem ordered : LocalLaw tab IsNat Ordered := by
  intro j xs g h arr
  obtain ⟨len,pay⟩ := shape h
  match j with
  | ⟨0,_⟩ =>
    change xs.length = 1 at len
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    have ok := pay v (by change (Field.param,v) ∈ [(Field.param,v)]; simp)
    change Arrange Kind.fold Ordered [(Field.param,v)] _ g at arr
    cases arr with
    | pass _ tail =>
      cases tail
      refine ⟨_,.lam,[v],.leafCase ok.1,_,_,rfl,?_⟩
      intro s ls
      exact construct (d := listD) (j := consTag) (vs := [v,s]) (cs := [.slot 1,.slot 0])
        (f := .slot 6) (.slot rfl rfl) (.cons (.slot rfl ok.2) ok.2
          (.cons (.slot rfl ls) ls .nil)) rfl
  | ⟨1,_⟩ =>
    change xs.length = 2 at len
    obtain ⟨x,y,rfl⟩ : ∃ x y, xs = [x,y] := by
      match xs with
      | x::y::zs => simp at len; subst zs; exact ⟨x,y,rfl⟩
      | [] | [_] => simp at len
    change Arrange Kind.fold Ordered [(Field.child,x),(.child,y)] _ g at arr
    cases arr with
    | pass e _ => simp at e
    | child _ left tail =>
      cases tail with
      | pass e _ => simp at e
      | child _ right rest =>
        cases rest
        obtain ⟨as,la,ba,ca,rfl,ha⟩ := left
        obtain ⟨bs,lb,bb,cb,rfl,hb⟩ := right
        refine ⟨_,.lam,as ++ bs,.forkCase la lb,_,_,rfl,?_⟩
        intro s ls
        rw [List.foldl_append]
        exact call (xs := bs) (c := .slot 1) (a := .app (.slot 3) (.slot 0))
          ⟨bb,cb,rfl,hb⟩ (.slot rfl rfl)
          (call (xs := as) ⟨ba,ca,rfl,ha⟩ (.slot rfl rfl) (.slot rfl ls) ls)
          (staysLive _ _ ls)


def applyTo (p : Producer trees IsNat) (s : Value) (n : Nat) : E Value := do
  let f ← pipeline p tab n
  eval n [f,s] (.app (.slot 0) (.slot 1))

-- The final state consists of the reversed visitation order followed
-- by the original state exactly once, even for nonempty initial lists.
theorem tailOnce (xs : List Value) (s : Value) :
    xs.foldl step s = xs.reverse.foldr cons s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [ih,step]

theorem endToEnd (p : Producer trees IsNat) (s : Value) (ls : live s = true) :
    ∃ xs, Leaves p.value xs ∧ Eventually (applyTo p s) (xs.reverse.foldr cons s) := by
  obtain ⟨f,⟨xs,leaves,body,cap,rfl,h⟩,m,hm⟩ := handoff p ⟨tab,ordered⟩
  have app : Runs [.closure true body cap,s] (.app (.slot 0) (.slot 1)) (xs.foldl step s) :=
    .app (.slot rfl rfl) (.slot rfl ls) ls (h s ls)
  obtain ⟨n,hn⟩ := app.eventually
  refine ⟨xs,leaves,n+m,fun k hk => ?_⟩
  unfold applyTo
  rw [hm k (by omega),← tailOnce]
  exact hn k (by omega)

example : applyTo made start 64 = .ok (cons (number 1) (cons (number 0) start)) := rfl

-- A local state invariant, including the actual interpretation of List Nat.
theorem preserve {I : Value → Prop}
    (push : ∀ v s, IsNat v → I s → I (cons v s))
    {tree xs} (order : Leaves tree xs) {s} (ok : I s) : I (xs.foldl step s) := by
  induction order generalizing s with
  | leafCase h => exact push _ _ h ok
  | forkCase _ _ l r => rw [List.foldl_append]; exact r (l ok)

theorem typedState (p : Producer trees IsNat) {s} (ok : Built listD IsNat s) :
    ∃ y, Built listD IsNat y ∧ Eventually (applyTo p s) y := by
  obtain ⟨xs,order,run⟩ := endToEnd p s ok.liveValue
  refine ⟨_,?_,run⟩
  rw [← tailOnce]
  apply preserve _ order ok
  intro v acc hv ha
  refine .make consTag [v,acc] rfl ?_ ?_
  · intro x hx
    change (Field.param,x) ∈ [(Field.param,v),(Field.child,acc)] at hx
    simp at hx
    exact hx.symm ▸ And.intro hv hv.liveValue
  · intro x hx
    change (Field.child,x) ∈ [(Field.param,v),(Field.child,acc)] at hx
    simp at hx
    exact hx.symm ▸ ha

end Tests.Handoff
