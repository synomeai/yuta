import K10

namespace Yuta.K10.Exchange
open K7

abbrev Order := Fin 3 → Fin 3
abbrev Inputs := Fin 3 → Value

def triple (x y z : α) : Fin 3 → α := fun i =>
  if i = 0 then x else if i = 1 then y else z

def pack (xs : Inputs) : Value :=
  .pair (some (xs 0)) (some (.pair (some (xs 1)) (some (xs 2))))

def invoke (c : Code) (xs : Inputs) :=
  run 10 [xs 0,xs 1,xs 2] (.app (.app (.app c (.var 0)) (.var 1)) (.var 2))

def ExactOrder (p : Order) (c : Code) : Prop :=
  ∀ xs : Inputs, invoke c xs = some (pack (xs ∘ p))

def Good (p : Order) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ (∀ i, p i ≠ i)

instance (p : Order) : Decidable (Good p) := by unfold Good; infer_instance

def PublicMove (c : Code) : Prop := ∃ p, Good p ∧ ExactOrder p c

def Refines (S T : Code → Prop) := ∀ c, S c → T c

theorem chain {A B C : Code → Prop} (ab : Refines A B) (bc : Refines B C) :
    Refines A C := fun c a => bc c (ab c a)

theorem publish {p : Order} (ok : Good p) : Refines (ExactOrder p) PublicMove :=
  fun _ h => ⟨p,ok,h⟩

-- Client observes the result of two consecutive calls on the SAME binding.
def TwoCalls (c d : Code) : Prop :=
  ∃ q, Good q ∧ ∀ xs : Inputs, ∃ ys : Inputs,
    invoke c xs = some (pack ys) ∧ invoke d ys = some (pack (xs ∘ q))

def Twice (c : Code) := TwoCalls c c

theorem squareGood (p : Order) (h : Good p) : Good (p ∘ p) := by
  refine ⟨fun i j e => h.1 i j (h.1 _ _ e), ?_⟩
  have finite : ∀ a b c : Fin 3, Good (triple a b c) →
      ∀ i, triple a b c (triple a b c i) ≠ i := by decide
  have eq : triple (p 0) (p 1) (p 2) = p := by
    funext i
    revert i
    simp [Fin.forall_fin_succ, triple]
  have r := finite (p 0) (p 1) (p 2)
  rw [eq] at r
  exact r h

theorem client : Refines PublicMove Twice := by
  rintro c ⟨p,h,runP⟩
  exact ⟨p ∘ p, squareGood p h, fun xs => ⟨xs ∘ p,runP xs,runP (xs ∘ p)⟩⟩

-- Only the provider adapter knows about the emitted de Bruijn indices.
def direct (p : Order) : Code :=
  .lam (.lam (.lam (.pack (some (.var (2 - (p 0).val)))
    (some (.pack (some (.var (2 - (p 1).val))) (some (.var (2 - (p 2).val))))))))

theorem directExact (p : Order) : ExactOrder p (direct p) := by
  intro xs
  have slot : ∀ i : Fin 3, [xs 2,xs 1,xs 0,xs 0,xs 1,xs 2][2-i.val]? = some (xs i) := by
    simp [Fin.forall_fin_succ]
  simp [invoke, direct, run, slot, pack]

def identify : (c : Code) → Option {p : Order // c = direct p}
  | .lam (.lam (.lam (.pack (some (.var i))
      (some (.pack (some (.var j)) (some (.var k))))))) =>
    if h : i < 3 ∧ j < 3 ∧ k < 3 then
      some ⟨triple ⟨2-i,by omega⟩ ⟨2-j,by omega⟩ ⟨2-k,by omega⟩, by
        simp [direct,triple]; omega⟩
    else none
  | _ => none

-- Distinct labels witness the route. Equal user values need not change.
def tags : Inputs := fun i => .atom i.val

theorem packInj {a b : Inputs} (h : pack a = pack b) : a = b := by
  simp [pack] at h
  funext i
  revert i
  simp [Fin.forall_fin_succ,h.1,h.2.1,h.2.2]

theorem uniqueOrder {p q : Order} {c : Code}
    (a : ExactOrder p c) (b : ExactOrder q c) : p = q := by
  have eq := packInj (Option.some.inj ((a tags).symm.trans (b tags)))
  funext i
  exact Fin.ext (Value.atom.inj (congrFun eq i))

theorem necessary {p : Order} {c : Code} (a : ExactOrder p c) :
    PublicMove c ↔ Good p := by
  constructor
  · rintro ⟨q,h,e⟩
    rw [uniqueOrder a e]
    exact h
  · exact fun ok => publish ok c a

theorem compatible {c d : Code} {p q : Order} (a : ExactOrder p c) (b : ExactOrder q d) :
    TwoCalls c d ↔ Good (p ∘ q) := by
  constructor
  · rintro ⟨r,ok,h⟩
    obtain ⟨ys,u,v⟩ := h tags
    have eq := packInj (Option.some.inj (u.symm.trans (a tags)))
    subst ys
    have e := packInj (Option.some.inj (v.symm.trans (b (tags ∘ p))))
    have same : r = p ∘ q := funext fun i => Fin.ext (Value.atom.inj (congrFun e i))
    exact same ▸ ok
  · exact fun ok => ⟨_,ok,fun xs => ⟨xs ∘ p,a xs,b (xs ∘ p)⟩⟩

def left : Order := triple 1 2 0
def right : Order := triple 2 0 1

-- For *any* proposed exact order, produce an accepted alternative
-- excluded by that stronger contract.
def alternative (p : Order) : Order := if p 0 = 1 then right else left

theorem excluded (p : Order) :
    PublicMove (direct (alternative p)) ∧ ¬ ExactOrder p (direct (alternative p)) := by
  have ok : Good (alternative p) := by unfold alternative; split <;> decide
  have differs : p 0 ≠ alternative p 0 := by
    unfold alternative
    split
    · rename_i h; rw [h]; decide
    · exact ‹p 0 ≠ 1›
  have e := directExact (alternative p)
  exact ⟨publish ok _ e, fun other => differs (congrFun (uniqueOrder other e) 0)⟩

theorem overSpecified (p : Order) : ¬Refines PublicMove (ExactOrder p) :=
  fun h => (excluded p).2 (h _ (excluded p).1)

theorem mixed : PublicMove (direct left) ∧ PublicMove (direct right) ∧
    ¬ TwoCalls (direct left) (direct right) :=
  ⟨publish (by decide : Good left) _ (directExact left),
   publish (by decide : Good right) _ (directExact right),
   fun h => (by decide : ¬Good (left ∘ right))
    ((compatible (directExact left) (directExact right)).mp h)⟩

structure Binding where
  program : Program
  order : Order
  exactRun : ExactOrder order program.code
  ok : Good order

theorem Binding.guarantee (b : Binding) : Twice b.program.code :=
  chain (publish b.ok) client _ b.exactRun

-- Fixed public interface for the pilot. The local Spec name and proof
-- names are private. Linking requires the exact operation and ABI.
private def matchesMove (s : Source) : Bool :=
  match s.params,s.result,s.law with
  | [⟨a,none⟩,⟨_,some (.leaf b)⟩,⟨_,some (.leaf c)⟩,⟨_,some (.leaf d)⟩],
    .pair (.leaf e) (.pair (.leaf f) (.leaf g)),some _ =>
    s.op == "move" && [b,c,d,e,f,g].all (· == a)
  | _,_,_ => false

def link (src : String) : Except String Binding := do
  let program ← build src
  unless matchesMove program.entry.decl do throw "expected move with three slots and a checked Eq"
  let some ⟨p,h⟩ := identify program.code | throw "unsupported projection"
  if ok : Good p then
    return ⟨program,p,by rw [h]; exact directExact p,ok⟩
  else throw "NoFixedPoint violated"

def unpack : Value → Option Inputs
  | .pair (some x) (some (.pair (some y) (some z))) => some (triple x y z)
  | _ => none

theorem unpackPack (xs : Inputs) : unpack (pack xs) = some xs := by
  have h : triple (xs 0) (xs 1) (xs 2) = xs := by
    funext i
    revert i
    simp [Fin.forall_fin_succ,triple]
  simp [unpack,pack,h]

def runTwo (c d : Code) (xs : Inputs) : Option Value :=
  (invoke c xs >>= unpack) >>= invoke d

theorem runTwoCorrect {c d : Code} (h : TwoCalls c d) :
    ∃ q, Good q ∧ ∀ xs, runTwo c d xs = some (pack (xs ∘ q)) := by
  obtain ⟨q,ok,steps⟩ := h
  refine ⟨q,ok,?_⟩
  intro xs
  obtain ⟨ys,u,v⟩ := steps xs
  simp [runTwo,u,unpackPack,v]

theorem Binding.execution (b : Binding) :
    ∃ q, Good q ∧ ∀ xs, runTwo b.program.code b.program.code xs = some (pack (xs ∘ q)) :=
  runTwoCorrect b.guarantee

def render (v : Option Value) : Except String String := do
  let some (.pair (some (.atom x)) (some (.pair (some (.atom y)) (some (.atom z))))) := v
    | throw "unexpected result"
  return s!"({x}, ({y}, {z}))"

def demo (src : String) : Except String String := do
  let b ← link src
  let code := b.program.code
  let other ← render (invoke (direct (alternative b.order)) tags)
  return s!"{b.program.entry.label}\nMove: {← render (invoke code tags)}\nTwice: {← render (runTwo code code tags)}\nExcluded by exact order: {other}"

end Yuta.K10.Exchange
