import Yuta.Surface_WasmMemory_Machine

namespace Surface.Wasm.Memory

def Live (s : Heap) (p n : Nat) : Prop :=
  0 < n ∧ s.width p = n ∧ p ∉ s.free n

def Owned (s : Heap) (p n : Nat) : Prop :=
  Live s p n ∧ s.outside p = false

def Apart (p n q k : Nat) := p + 8*n ≤ q ∨ q + 8*k ≤ p

-- A finite witness for the actual chain of i64 successor words.
def Links (m : Nat → Word) (h : Nat) : List Nat → Prop
  | [] => h = 0
  | p::ps => h = p ∧ Links m (m (addr p 0)).val ps

structure Good (s : Heap) : Prop where
  start : 0 < s.start
  table : s.start ≤ s.base
  entry : s.base ≤ s.entry
  floor : s.entry ≤ s.top
  aligned : s.top % 8 = 0
  room : s.top ≤ s.pages * page
  bound : s.pages ≤ 65536
  fit : ∀ p, 0 < s.width p → s.base ≤ p ∧ p + 8*s.width p ≤ s.top ∧ p % 8 = 0
  separate : ∀ p q, 0 < s.width p → 0 < s.width q → p ≠ q → Apart p (s.width p) q (s.width q)
  listed : ∀ n p, p ∈ s.free n → n ∈ s.sizes ∧ 0 < n ∧ s.width p = n ∧ s.outside p = false
  unique : ∀ n, (s.free n).Nodup
  links : ∀ n, Links s.mem (s.head n) (s.free n)
  borrowed : ∀ p, s.outside p = true → 0 < s.width p

-- Separation from the resulting free list follows from Good.disjoint_free.
def Fresh (s t : Heap) (p n : Nat) : Prop :=
  Good t ∧ Owned t p n ∧
  ∀ q k, Live s q k → Apart p n q k

def UnchangedOff (s t : Heap) (p n : Nat) :=
  ∀ q, q < p ∨ p + 8*n ≤ q → t.mem q = s.mem q

end Surface.Wasm.Memory
