import research.Memory.Acceptance

/-! Rebuild an exclusive root with a new kind and a permutation of its
    fields. The reference implementation retires the root and allocates a
    fresh one. The optimized implementation replaces the root at its address.
    This lemma concerns first-order readback and physical accounting. -/
namespace Yuta.Memory.InPlace
open Model

variable {h : Heap} {a : History} {i : Nat} {b : Box} {r : List Value}
  {k : Kind} {fs : List Slot}

def reuseAt (h : Heap) (i : Nat) (k : Kind) (fs : List Slot) :=
  h.set i (some ⟨k,fs,none⟩)
def fresh (h : Heap) (i : Nat) (k : Kind) (fs : List Slot) :=
  h.set i none ++ [some ⟨k,fs,none⟩]

theorem reuseLedger (l : Ledger a h (.ptr i :: r)) (get : cell h i = some b)
    (ex : b.refs = none) (perm : (vals fs).Perm (vals b.fields)) :
    Ledger (a.set i (k,fs)) (reuseAt h i k fs) (.ptr i :: r) := by
  unfold reuseAt
  have lt := (List.getElem?_eq_some_iff.mp (getCell get)).choose
  have la : i < a.length := l.size ▸ lt
  refine ⟨by simp [l.size],?_,?_⟩
  · intro j c e
    by_cases eq : i = j
    · subst j
      rw [setHere get] at e
      cases e
      exact ⟨by simp [la],by simp [count],fun n m => (l.matchBox _ _ get).2.2 n (perm.mem_iff.mp m)⟩
    · rw [setOther eq] at e
      simpa [eq] using l.matchBox _ _ e
  · intro j
    have q := updateEdges (getCell get) (some ⟨k,fs,none⟩) (.ptr j)
    change _ + (vals b.fields).count _ = _ + (vals fs).count _ at q
    rw [perm.count_eq] at q
    have eq := Nat.add_right_cancel q
    unfold incoming
    rw [eq,← incoming,← l.balance]
    by_cases ij : i = j
    · subst j
      simp [rc,setHere get,get,count,ex]
    · simp [rc,setOther ij]

theorem retire (l : Ledger a h (.ptr i :: r)) (get : cell h i = some b)
    (ex : b.refs = none) (perm : (vals fs).Perm (vals b.fields)) :
    Ledger a (h.set i none) (vals fs ++ r) := by
  obtain ⟨t,last,act,led,_⟩ := l.remove get
  simp [release,getCell get,ex,pure,Except.pure] at act
  obtain ⟨rfl,rfl⟩ := act
  exact led.change (fun j => by simp [perm.count_eq])

/-- The base heap can contain holes. Only agreement on *live* cells is
    required. Transport works for readback in either direction. -/
theorem transport {src dst v d} (l : Ledger a h r)
    (left : ∀ j c, cell h j = some c → cell src j = some c)
    (right : ∀ j c, cell h j = some c → cell dst j = some c)
    (read : Reads src v d) (path : ∀ j, v = .ptr j → Reach h r j) :
    Reads dst v d := by
  induction read using Reads.rec
    (motive_2 := fun xs ds _ => (∀ j, Value.ptr j ∈ vals xs → Reach h r j) → ReadFields dst xs ds) with
  | pair e tag _ ih | node e tag _ ih =>
    have p := path _ rfl
    obtain ⟨c,get⟩ := l.reachLive p
    cases (left _ _ get).symm.trans e
    first
    | exact .pair (right _ _ get) tag (ih fun _ hit => .field p get hit)
    | exact .node (right _ _ get) tag (ih fun _ hit => .field p get hit)
  | nil => exact .nil
  | cons _ _ x xs =>
    rename_i seen
    exact .cons (x fun j e => seen j (by simp [vals,e])) (xs fun j m => seen j (.tail _ m))

theorem rootRead {src dst i j d} (l : Ledger a h (vals fs ++ r))
    (left : ∀ j c, cell h j = some c → cell src j = some c)
    (right : ∀ j c, cell h j = some c → cell dst j = some c)
    (old : cell src i = some ⟨k,fs,none⟩)
    (new : cell dst j = some ⟨k,fs,none⟩)
    (read : Reads src (.ptr i) d) : Reads dst (.ptr j) d := by
  have fields : ∀ xs ds, ReadFields src xs ds →
      (∀ v ∈ vals xs, v ∈ vals fs) → ReadFields dst xs ds := by
    intro xs
    induction xs with
    | nil => intro _ q _; cases q; exact .nil
    | cons x xs ih =>
      intro ds q sub
      cases q with
      | cons u v =>
        exact .cons (transport l left right u fun n e =>
          .root (List.mem_append_left _ (sub _ (by simp [vals,e]))))
          (ih _ v (fun _ m => sub _ (.tail _ m)))
  cases read with
  | pair e tag args =>
    cases old.symm.trans e
    exact .pair new tag (fields _ _ args (fun _ m => m))
  | node e tag args =>
    cases old.symm.trans e
    exact .node new tag (fields _ _ args (fun _ m => m))

/-- No disjointness certificate is needed beyond a balanced heap, the root
    to consume and its exclusive reference flag. Structural observation
    includes the whole data tree of every remaining root. -/
theorem equivalent (l : Ledger a h (.ptr i :: r)) (get : cell h i = some b)
    (ex : b.refs = none) (perm : (vals fs).Perm (vals b.fields)) (k : Kind) :
    Ledger (a.set i (k,fs)) (reuseAt h i k fs) (.ptr i :: r) ∧
    Ledger (a ++ [(k,fs)]) (fresh h i k fs) (.ptr h.length :: r) ∧
    (∀ d, Reads (reuseAt h i k fs) (.ptr i) d ↔ Reads (fresh h i k fs) (.ptr h.length) d) ∧
    (∀ v ∈ r, ∀ d, Reads (reuseAt h i k fs) v d ↔ Reads (fresh h i k fs) v d) ∧
    (∀ v ∈ r, ∀ d, Reads h v d ↔ Reads (reuseAt h i k fs) v d) := by
  have base := retire l get ex perm
  have unchanged : ∀ j c, cell (h.set i none) j = some c → cell h j = some c := by
    intro j c e
    by_cases ij : i = j
    · subst j; rw [setHere get] at e; contradiction
    · rwa [setOther ij] at e
  have u : ∀ j c, cell (h.set i none) j = some c → cell (reuseAt h i k fs) j = some c := by
    intro j c e
    by_cases ij : i = j
    · subst j; rw [setHere get] at e; contradiction
    · unfold reuseAt; rw [setOther ij]; exact unchanged _ _ e
  have v : ∀ j c, cell (h.set i none) j = some c → cell (fresh h i k fs) j = some c := by
    intro j c e
    have lt := (List.getElem?_eq_some_iff.mp (getCell e)).choose
    unfold fresh cell
    rw [List.getElem?_append_left lt]
    exact e
  have p : cell (reuseAt h i k fs) i = some ⟨k,fs,none⟩ := setHere get _
  have q : cell (fresh h i k fs) h.length = some ⟨k,fs,none⟩ := by
    simp [fresh,cell]
  refine ⟨reuseLedger l get ex perm,by simpa [fresh] using base.add k,
    fun _ => ⟨rootRead base u v p q,rootRead base v u q p⟩,?_,?_⟩
  all_goals
    intro x m d
    have path : ∀ j, x = .ptr j → Reach (h.set i none) (vals fs ++ r) j := by
      rintro j rfl; exact .root (List.mem_append_right _ m)
  · exact ⟨fun rd => transport base u v rd path,fun rd => transport base v u rd path⟩
  · exact ⟨fun rd => transport base unchanged u rd path,fun rd => transport base u unchanged rd path⟩

#print axioms equivalent
end Yuta.Memory.InPlace

namespace Yuta.Memory.InPlace
open Model Yuta.Term Yuta.Admission

/-- At every reachable step of every generated program, an arbitrary
    non-copyable root may be rebuilt in place with the same observations
    as fresh construction. This compares the two results of the local
    operation, not arbitrary machine continuations. -/
def LocalReuse (s : _root_.Yuta.Typing.Sig) (t : Expr) (p : Program) :=
  ∃ names ty, Origin s t p names ty ∧
    ∀ n pre i post, let state := run n (init p)
      roots state = pre ++ .ptr i :: post → ¬ shareAt s ty i →
      ∃ b, cell (heapOf state) i = some b ∧ b.refs = none ∧
        ∀ k fs, (vals fs).Perm (vals b.fields) →
          let h := heapOf state
          let u := reuseAt h i k fs
          let v := fresh h i k fs
          (∀ d, Reads u (.ptr i) d ↔ Reads v (.ptr h.length) d) ∧
          (∀ x ∈ pre ++ post, ∀ d, Reads u x d ↔ Reads v x d) ∧
          (∀ x ∈ pre ++ post, ∀ d, Reads h x d ↔ Reads u x d)

theorem localReuse {s t p} (g : Guarantees s t p) : LocalReuse s t p := by
  obtain ⟨names,ty,origin,policy⟩ := g.2.2.2.2
  refine ⟨names,ty,origin,?_⟩
  intro n pre i post state eq no
  obtain ⟨a,l⟩ := accounts g.2.2.2.1 n
  have ledger : Ledger a (heapOf state) (.ptr i :: (pre ++ post)) := by
    apply l.change
    intro j
    change (roots state).count _ = _
    rw [eq]
    simp only [List.count_append,List.count_cons]
    omega
  obtain ⟨b,get⟩ := ledger.live (.head _)
  have ex := ((policy n).2.2 i b get no).1
  exact ⟨b,get,ex,fun k _ perm => (equivalent ledger get ex perm k).2.2⟩

theorem checked {d : Surface.Kernel} {t A : Expr}
    (ok : d.accepts t A = true) (whole : Whole d.module.items) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t))
      (LocalReuse d.fams.sig ((scope d.module.items).at_ (d.entry t))) :=
  (Surface.Kernel.memory ok whole).map fun _ g => localReuse g

#print axioms checked
end Yuta.Memory.InPlace
