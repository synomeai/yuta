import research.CSZ.Protocol
import research.CSZ.BoundaryCases

namespace ProtocolCases
open Protocol
abbrev Pair := Bool × Bool
def selectBit (x : Pair) (i : Bool) := if i then x.2 else x.1

theorem late : Exact id (fun i x => selectBit x i) selectBit :=
  ⟨fun _ m => m,fun _ _ => rfl⟩

theorem distinct (x z : Pair) (e : selectBit x = selectBit z) : x = z :=
  Prod.ext (congrFun e false) (congrFun e true)

theorem early {M : Type} (save : Pair → M)
    (ok : Exact (fun _ => ()) (fun _ => save) selectBit) :
    ∀ x z, save x = save z → x = z :=
  fun x z e => distinct x z ((snapshot save selectBit).mp ok x z e)

theorem noBit (save : Pair → Bool) :
    ¬ Exact (fun _ => ()) (fun _ => save) selectBit := by
  intro ok
  have sep := early save ok
  have a := mt (sep (false,false) (false,true)) (by decide)
  have b := mt (sep (false,false) (true,false)) (by decide)
  have c := mt (sep (false,true) (true,false)) (by decide)
  cases e : save (false,false) <;> cases f : save (false,true) <;>
    cases g : save (true,false) <;> simp_all

theorem direction (q : Bool → Bool) :
    (∃ d : Pair → Bool → Bool, ∀ x y, d x (q y) = selectBit x y) ↔ q false ≠ q true := by
  rw [source]
  constructor
  · exact fun h e => Bool.false_ne_true (h (false,true) false true e)
  · intro h x y z e
    cases y <;> cases z <;> simp_all

-- New observation: parity cannot be decoded from just the requested bit.
theorem breakWire : ¬ Exact id (fun i x => selectBit x i)
    (fun x _ => xor x.1 x.2) := by
  intro ok
  exact Bool.false_ne_true ((separate _ _ _).mp ok false (false,false) (false,true) rfl)

-- Every pair admits a common choice, yet the whole class does not.
abbrev safe (x h : Fin 3) := x ≠ h
example : ∀ x y : Fin 3, ∃ h, safe x h ∧ safe y h := by decide
example : ¬ Place (fun _ => ()) safe := by
  rintro ⟨c,h⟩
  exact h (c ()) rfl
example : Place id safe := by
  exact ⟨fun x => x+1,by decide⟩

-- Independent versions per field. Request one tag before reading stored data.
open BoundaryCases
def run (versions : Pair) (field reader : Bool) (a b : UInt8) :=
  let tag := selectBit versions field
  upgrade tag reader (tag != reader) a b

#guard [false,true].all fun l => [false,true].all fun r =>
  [false,true].all fun field => [false,true].all fun reader =>
    [(0,255),(42,42),(19,0)].all fun (a,b) =>
      match run (l,r) field reader a b with
      | .ok (true,true) => true
      | _ => false

-- No function of the stored bytes alone can decode both untagged formats.
theorem ambiguous :
    ¬ ∃ d : Pair → Pair, ∀ rev p, d (layout rev p) = p := by
  rintro ⟨d,h⟩
  have e : (false,true) = (true,false) := (h false (false,true)).symm.trans (h true (true,false))
  exact Bool.false_ne_true (congrArg Prod.fst e)

#print axioms Protocol.retain
#print axioms Protocol.patch
#print axioms Protocol.place
#print axioms noBit
end ProtocolCases

namespace ProtocolCases
open Protocol

-- Option.none means current lookup. Some j additionally combines field j.
def versions {J : Type} (mode : Option J) (x : J → Bool) (y : J) :=
  match mode with
  | none => x y
  | some j => xor (x y) (x j)

theorem futureWidth {J M Q : Type} (ask : J → Q) (send : Q → (J → Bool) → M)
    (ok : Ready ask send versions) (y : J) (x z : J → Bool)
    (e : send (ask y) x = send (ask y) z) : x = z := by
  have base : x y = z y := (separate _ _ _).mp (ok none) y x z e
  funext j
  by_cases same : j = y
  · rw [same,base]
  have extra : xor (x y) (x j) = xor (z y) (z j) :=
    (separate _ _ _).mp (ok (some j)) y x z e
  rw [base] at extra
  cases a : z y <;> simp [a] at extra <;> exact extra

theorem fullReply {J Q : Type} (ask : J → Q) :
    Ready ask (fun _ x => x) (@versions J) :=
  fun i => ⟨fun y m => versions i m y,fun _ _ => rfl⟩

#print axioms Protocol.readyIff
#print axioms futureWidth
end ProtocolCases
