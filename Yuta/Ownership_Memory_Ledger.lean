import Yuta.Ownership_Memory_Machine

/-! Physical accounting for the erased machine. The immutable allocation
history is used only in proofs and contains no reference counts. -/
namespace Yuta.Memory.Model

abbrev History := List (Kind × List Slot)
abbrev vals (s : List Slot) := s.map Slot.val
def cell (h : Heap) (i : Nat) := h[i]?.join
def count (b : Box) := b.refs.getD 1
def rc (h : Heap) (i : Nat) := ((cell h i).map count).getD 0
def fields (c : Option Box) := (c.map (fun b => vals b.fields)).getD []
def edges (h : Heap) := h.flatMap fields
def incoming (h : Heap) (r : List Value) (i : Nat) :=
  r.count (.ptr i) + (edges h).count (.ptr i)

structure Ledger (a : History) (h : Heap) (r : List Value) : Prop where
  size : h.length = a.length
  matchBox : ∀ i b, cell h i = some b →
    a[i]? = some (b.kind,b.fields) ∧ 0 < count b ∧
      ∀ j, Value.ptr j ∈ vals b.fields → j < i
  balance : ∀ i, rc h i = incoming h r i

variable {a : History} {h : Heap} {r s : List Value} {i : Nat} {b : Box}

theorem empty : Ledger [] [] [] := by
  refine ⟨rfl,?_,?_⟩ <;> simp [cell,rc,incoming,edges]

theorem Ledger.change (l : Ledger a h r)
    (eq : ∀ i, r.count (.ptr i) = s.count (.ptr i)) : Ledger a h s :=
  ⟨l.size,l.matchBox,fun i => by rw [l.balance,incoming,incoming,eq]⟩

theorem Ledger.live (l : Ledger a h r) (p : Value.ptr i ∈ r) :
    ∃ b, cell h i = some b := by
  have m := l.balance i
  have n := List.count_pos_iff.mpr p
  unfold incoming rc at m
  cases e : cell h i with
  | some b => exact ⟨_,rfl⟩
  | none => simp [e] at m; omega

theorem getCell (e : cell h i = some b) : h[i]? = some (some b) := by
  unfold cell at e
  cases q : h[i]? <;> simp_all

theorem updateEdges (e : h[i]? = some x) (y : Option Box) (v : Value) :
    (edges (h.set i y)).count v + (fields x).count v =
    (edges h).count v + (fields y).count v := by
  induction h generalizing i with
  | nil => simp at e
  | cons z h ih =>
    cases i with
    | zero =>
      simp at e
      subst x
      simp [edges]
      <;> omega
    | succ i =>
      have q := ih (i := i) (by simpa using e)
      simp [edges] at q ⊢
      omega

theorem setOther (ne : i ≠ j) (x : Option Box) :
    cell (h.set i x) j = cell h j := by
  simp [cell,ne]

theorem setHere (e : cell h i = some b) (x : Option Box) : cell (h.set i x) i = x := by
  have lt := List.getElem?_eq_some_iff.mp (getCell e)
  simp [cell,lt.choose]

-- A local update may only change the counter or retire this box.
theorem Ledger.update (l : Ledger a h r) (e : cell h i = some b)
    (x : Option Box)
    (shape : ∀ c, x = some c → c.kind = b.kind ∧ c.fields = b.fields ∧ 0 < count c)
    (flow : ∀ j, s.count (.ptr j) + (fields x).count (.ptr j) +
        (if i = j then count b else 0) =
      r.count (.ptr j) + (vals b.fields).count (.ptr j) +
        (if i = j then (x.map count).getD 0 else 0)) :
    Ledger a (h.set i x) s := by
  refine ⟨by simpa using l.size,?_,?_⟩
  · intro j c f
    by_cases eq : i = j
    · subst j
      rw [setHere e] at f
      obtain ⟨k,w,pos⟩ := shape _ f
      obtain ⟨m,_,old⟩ := l.matchBox _ _ e
      exact ⟨by rw [k,w,m],pos,by rw [w]; exact old⟩
    · rw [setOther eq] at f
      exact l.matchBox _ _ f
  · intro j
    have q := updateEdges (getCell e) x (.ptr j)
    have z := l.balance j
    have f := flow j
    change (edges _).count _ + (vals b.fields).count _ = _ at q
    unfold incoming at *
    unfold rc at z ⊢
    by_cases eq : i = j
    · subst j
      rw [setHere e]
      rw [e] at z
      simp only [↓reduceIte,Option.map_some,Option.getD_some] at z f
      omega
    · rw [setOther eq]
      simp only [eq,↓reduceIte] at f
      omega

theorem Ledger.add (l : Ledger a h (vals fs ++ r)) (k : Kind) :
    Ledger (a ++ [(k,fs)]) (h ++ [some ⟨k,fs,none⟩]) (.ptr h.length :: r) := by
  have old : ∀ j, Value.ptr j ∈ vals fs ++ r → j < h.length := by
    intro j m
    obtain ⟨_,e⟩ := l.live m
    exact (List.getElem?_eq_some_iff.mp (getCell e)).choose
  refine ⟨by simp [l.size],?_,?_⟩
  · intro i b e
    unfold cell at e
    by_cases lt : i < h.length
    · rw [List.getElem?_append_left lt] at e
      rw [List.getElem?_append_left (l.size ▸ lt)]
      exact l.matchBox _ _ e
    · rw [List.getElem?_append_right (by omega)] at e
      cases d : i - h.length with
      | zero =>
        have eq : i = h.length := by omega
        subst i
        simp at e
        subst b
        exact ⟨by simp [l.size],by exact Nat.zero_lt_one,fun j m => old j (List.mem_append_left _ m)⟩
      | succ n => simp [d] at e
  · intro j
    have z := l.balance j
    simp only [rc,cell,incoming,edges,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_append,List.count_cons] at z ⊢
    by_cases lt : j < h.length
    · rw [List.getElem?_append_left lt]
      simp [fields,show h.length ≠ j by omega]
      omega
    · rw [List.getElem?_append_right (by omega)]
      rw [List.getElem?_eq_none (by omega)] at z
      cases d : j - h.length with
      | zero =>
        have eq : j = h.length := by omega
        subst j
        simp [fields,count] at z ⊢
        <;> omega
      | succ n =>
        simp [fields,show h.length ≠ j by omega] at z ⊢
        <;> omega


theorem fieldEdge (e : cell h i = some b) (m : v ∈ vals b.fields) :
    v ∈ edges h := by
  exact List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? (getCell e),m⟩

theorem Ledger.target (l : Ledger a h r) (p : Value.ptr i ∈ r ++ edges h) :
    ∃ b, cell h i = some b := by
  have m := l.balance i
  have n := List.count_pos_iff.mpr p
  rw [List.count_append] at n
  unfold incoming rc at m
  cases e : cell h i with
  | some b => exact ⟨_,rfl⟩
  | none => simp [e] at m; omega

theorem Ledger.copy (l : Ledger a h r) (mem : v ∈ r ++ edges h) :
    ∃ h', retain h v = .ok h' ∧ Ledger a h' (v::r) ∧ edges h' = edges h := by
  cases v with
  | unit | moved => exact ⟨_,rfl,l.change (by simp),rfl⟩
  | ptr i =>
    obtain ⟨b,e⟩ := l.target mem
    let c := { b with refs := some (count b + 1) }
    refine ⟨h.set i (some c),by simp [retain,read,getCell e,c,count]; rfl,?_,?_⟩
    · apply l.update e
      · intro c' e'; cases e'
        exact ⟨rfl,rfl,Nat.succ_pos _⟩
      · intro j
        by_cases eq : i = j <;> simp [eq,fields,c,count] <;> omega
    · have eq : fields (some c) = fields (some b) := rfl
      have aux : ∀ (xs : Heap) (n : Nat), xs[n]? = some (some b) →
          edges (xs.set n (some c)) = edges xs := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          intro n q
          cases n with
          | zero => simp at q; subst x; simp only [edges,List.set_cons_zero,List.flatMap_cons,eq]
          | succ n =>
            have y := ih n (by simpa using q)
            simp [edges] at y ⊢
            exact y
      exact aux _ _ (getCell e)

theorem Ledger.copyAll (l : Ledger a h r) (fs : List Slot)
    (ok : ∀ v ∈ vals fs, v ∈ edges h) :
    ∃ h', fs.foldlM (fun acc x => retain acc x.val) h = .ok h' ∧
      Ledger a h' (vals fs ++ r) := by
  induction fs generalizing h r with
  | nil => exact ⟨_,rfl,l⟩
  | cons x xs ih =>
    obtain ⟨u,p,q,z⟩ := l.copy (v := x.val) (List.mem_append_right _ (ok _ (by simp [vals])))
    obtain ⟨t,d,f⟩ := ih q (by rw [z]; intro v m; exact ok _ (List.mem_cons_of_mem _ m))
    refine ⟨t,?_,f.change ?_⟩
    · simp [List.foldlM_cons,p,bind,Except.bind] at d ⊢
      exact d
    · intro i; simp [vals,List.count_cons]; omega

theorem Ledger.remove (l : Ledger a h (.ptr i :: r)) (e : cell h i = some b) :
    ∃ t last, release h i = .ok (t,last) ∧
      Ledger a t ((if last then vals b.fields else []) ++ r) ∧
      (last = false → ∀ v ∈ vals b.fields, v ∈ edges t) := by
  have pos := (l.matchBox _ _ e).2.1
  have final (n : count b = 1) (q : release h i = .ok (h.set i none,true)) :
      ∃ t last, release h i = .ok (t,last) ∧
        Ledger a t ((if last then vals b.fields else []) ++ r) ∧
        (last = false → ∀ v ∈ vals b.fields, v ∈ edges t) := by
    refine ⟨_,_,q,l.update e none (by simp) ?_,by simp⟩
    intro j
    by_cases eq : i = j <;> simp [eq,n,fields] <;> omega
  cases z : b.refs with
  | none => exact final (by simp [count,z]) (by simp [release,pure,Except.pure,getCell e,z])
  | some n =>
    match n with
    | 0 => simp [count,z] at pos
    | 1 => exact final (by simp [count,z]) (by simp [release,pure,Except.pure,getCell e,z])
    | n+2 =>
      let c := {b with refs := some (n+1)}
      refine ⟨h.set i (some c),false,by simp [release,pure,Except.pure,getCell e,z,c],l.update e _ ?_ ?_,?_⟩
      · intro c' e'; cases e'; exact ⟨rfl,rfl,Nat.succ_pos _⟩
      · intro j
        by_cases eq : i = j <;> simp [eq,fields,c,count,z] <;> omega
      · intro _ v m
        exact fieldEdge (b := c) (setHere e _) m

theorem Ledger.openBox (l : Ledger a h (.ptr i :: r)) (e : cell h i = some b) :
    ∃ t, unpack h (.ptr i) = .ok (t,b) ∧ Ledger a t (vals b.fields ++ r) := by
  obtain ⟨u,last,q,d,keep⟩ := l.remove e
  cases last with
  | true => exact ⟨_,by simp [unpack,unpackWith,read,getCell e,q,bind,Except.bind,pure,Except.pure],d⟩
  | false =>
    obtain ⟨t,n,f⟩ := d.copyAll b.fields (keep rfl)
    refine ⟨t,?_,f⟩
    simp [unpack,unpackWith,read,getCell e,q,bind,Except.bind,pure,Except.pure,n]

end Yuta.Memory.Model
