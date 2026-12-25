import Std

namespace Fixed
set_option autoImplicit false

variable {α : Type} {n : Nat}

-- Offset may equal n at the wrap boundary. Avoid adding before testing.
def pos (n h k : Nat) := if k < n - h then h + k else k - (n - h)
def next (n h : Nat) := if h = n - 1 then 0 else h + 1

theorem bounded {h k : Nat} (a : h < n) (b : k < n) : pos n h k < n := by
  unfold pos
  split <;> omega

theorem distinct {h i j : Nat} (a : h < n) (b : i < n) (c : j < n) :
    pos n h i = pos n h j ↔ i = j := by
  unfold pos
  split <;> split <;> omega

theorem shifted {h k : Nat} (a : h < n) (b : k < n) :
    pos n (next n h) k = pos n h (k+1) := by
  unfold pos next
  by_cases e : h = n - 1
  · rw [ite_eq_left e]; split <;> split <;> omega
  · rw [ite_eq_right e]; split <;> split <;> omega

structure Ring (α : Type) (n : Nat) where
  cells : Vector (Option α) n
  head : Fin n
  used : Nat
  bound : used ≤ n

def init (positive : 0 < n) : Ring α n :=
  ⟨Vector.replicate n none,⟨0,positive⟩,0,Nat.zero_le _⟩

def Valid (r : Ring α n) (xs : List α) :=
  r.used = xs.length ∧ ∀ k (b : k < n),
    r.cells[pos n r.head k]'(bounded r.head.isLt b) = xs[k]?

theorem initial (p : 0 < n) : Valid (init p) ([] : List α) := by
  simp [Valid,init]

def put (r : Ring α n) (x : α) : Ring α n × Option α :=
  if b : r.used < n then
    (⟨r.cells.set (pos n r.head r.used) (some x) (bounded r.head.isLt b),
      r.head,r.used+1,b⟩,none)
  else (r,some x)

def get (r : Ring α n) : Ring α n × Option α :=
  if r.used = 0 then (r,none)
  else
    let a := r.head.isLt
    let b := r.bound
    (⟨r.cells.set r.head.val none a,⟨next n r.head,by unfold next; split <;> omega⟩,
      r.used-1,by omega⟩,r.cells[r.head.val])

theorem putOK {r : Ring α n} {xs : List α} (v : Valid r xs) (x : α) :
    if xs.length < n then Valid (put r x).1 (xs ++ [x]) ∧ (put r x).2 = none
    else Valid (put r x).1 xs ∧ (put r x).2 = some x := by
  have len := v.1
  by_cases b : r.used < n
  · rw [ite_eq_left (by omega),put,dite_eq_left b]
    refine ⟨⟨by simp [len],?_⟩,rfl⟩
    intro k hk
    simp only [Vector.getElem_set,distinct r.head.isLt b hk,v.2 k hk,List.getElem?_append]
    by_cases lt : k < xs.length
    · rw [ite_eq_left lt,ite_eq_right (by omega)]
    rw [ite_eq_right lt,List.getElem?_eq_none (by omega : xs.length ≤ k)]
    by_cases eq : r.used = k
    · simp [eq,← len]
    · have h : k - xs.length = k - xs.length - 1 + 1 := by omega
      rw [ite_eq_right eq,h,List.getElem?_cons_succ]
      simp
  · rw [ite_eq_right (by omega),put,dite_eq_right b]
    exact ⟨v,rfl⟩

theorem getOK {r : Ring α n} {xs : List α} (v : Valid r xs) :
    Valid (get r).1 xs.tail ∧ (get r).2 = xs.head? := by
  have a := r.head.isLt
  have b := r.bound
  have len := v.1
  cases xs with
  | nil =>
    simp only [List.length_nil] at len
    rw [get,ite_eq_left len]
    exact ⟨v,rfl⟩
  | cons x xs =>
    simp only [List.length_cons] at len
    rw [get,ite_eq_right (by omega)]
    have zero : pos n r.head 0 = r.head := by unfold pos; split <;> omega
    refine ⟨⟨by simp [len],?_⟩,?_⟩
    · intro k hk
      simp only [List.tail_cons,Vector.getElem_set,shifted a hk]
      by_cases last : k + 1 = n
      · have eq : r.head.val = pos n r.head (k+1) := by unfold pos; split <;> omega
        rw [ite_eq_left eq,List.getElem?_eq_none (by omega)]
      · have ok : k+1 < n := by omega
        have ne : r.head.val ≠ pos n r.head (k+1) := by unfold pos; split <;> omega
        rw [ite_eq_right ne,v.2 (k+1) ok,List.getElem?_cons_succ]
    · have first := v.2 0 (by omega)
      simp only [zero] at first
      exact first

#print axioms initial
#print axioms putOK
#print axioms getOK
end Fixed

namespace Fixed
set_option autoImplicit false
variable {α : Type} {n : Nat}

-- Planning has no access to cells. Count one read and one write for a take.
inductive Action (α : Type) (n : Nat) where
  | stay (reply : Option α)
  | store (i : Fin n) (x : α)
  | take (i : Fin n)

def plan (h : Fin n) (used : Nat) (request : Option α) : Action α n :=
  match request with
  | some x =>
    if b : used < n then .store ⟨pos n h used,bounded h.isLt b⟩ x
    else .stay (some x)
  | none => if used = 0 then .stay none else .take h

def execute (cells : Vector (Option α) n) :
    Action α n → (Vector (Option α) n × Option α) × Nat
  | .stay y => ((cells,y),0)
  | .store i x => ((cells.set i.val (some x) i.isLt,none),1)
  | .take i => ((cells.set i.val none i.isLt,cells[i.val]),2)

theorem accessBound (r : Ring α n) (req : Option α) :
    let result := match req with | some x => put r x | none => get r
    let run := execute r.cells (plan r.head r.used req)
    run.1 = (result.1.cells,result.2) ∧ run.2 ≤ (if req.isSome then 1 else 2) := by
  cases req with
  | some x =>
    by_cases b : r.used < n <;> simp [plan,put,b,execute]
  | none =>
    by_cases b : r.used = 0 <;> simp [plan,get,b,execute]

#print axioms accessBound
end Fixed
