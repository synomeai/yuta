import SharedHeap

/-! A context cut and two ways of delivering an introduction. -/
namespace ContextPlace
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule
open SharedHeap (Running Local readSet entry)
open CommonStep.Machine

variable {s : Store} {h : Owner.Memory} {L : Owner.Tickets} {p : Nat}
  {a : History} {bs : Blocks} {ops body : List Op} {args rest ys : Stack} {op : Op}

-- The union of the groups is already present in the original mask.
theorem mask {I : Type} {jobs : I → List Job} {js : List Job} {ids : List I}
    (cover : ∀ j, j ∈ ids) (perm : js.Perm (ids.flatMap jobs)) (k : Nat) :
    readSet js k = true ↔ ∃ j, readSet (jobs j) k = true := by
  have join (l : List I) :
      readSet (l.flatMap jobs) k = true ↔ ∃ j ∈ l, readSet (jobs j) k = true := by
    induction l with
    | nil => simp [readSet,trees,Trees.reads]
    | cons j l ih =>
      rw [List.flatMap_cons,readSet,(Schedule.split _ _).2,Bool.or_eq_true]
      change readSet (jobs j) k = true ∨ readSet (l.flatMap jobs) k = true ↔ _
      simp [ih]
  rw [show readSet js = readSet (ids.flatMap jobs) from (Schedule.invariant perm).2,join]
  simp [cover]

-- Factor all entry roots through the unsplit substitution. This lemma
-- only needs the masks and Stock, independently of any store or schedule.
theorem groupRoots {I : Type} {jobs : I → List Job} {js : List Job}
    {D : Fams} {b : Book} {g : Ctx} {σ : UK3.Sub} {r : Rho}
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (stock : Stock D.sig b g σ r (bill js) (readSet js))
    {ids : List I} (cover : ∀ j, j ∈ ids) (perm : js.Perm (ids.flatMap jobs))
    (starts : I → Blocks) :
    (∃ j, Live.Visible (entry a r (jobs j) (starts j)) p) ↔
      ∃ k, Lifetime.Via a b σ r (readSet js) k p := by
  classical
  have part (j : I) : ∃ q, js.Perm (jobs j ++ q) :=
    ⟨_,perm.trans ((List.perm_cons_erase (cover j)).flatMap_right jobs)⟩
  have via (j : I) : Live.Visible (entry a r (jobs j) (starts j)) p ↔
      ∃ k, Lifetime.Via a b σ r (readSet (jobs j)) k p :=
    Lifetime.roots (SharedHeap.narrow (part j).choose_spec all stock)
  simp only [via]
  constructor
  · rintro ⟨j,k,hit,path⟩
    exact ⟨k,(mask cover perm k).mpr ⟨j,hit⟩,path⟩
  · rintro ⟨k,seen,path⟩
    obtain ⟨j,hit⟩ := (mask cover perm k).mp seen
    exact ⟨j,k,hit,path⟩

-- All groups use the same substitution. No disjointness or privacy premise
-- is needed for this cut, including when p was shared.
theorem cut {I : Type} {code starts : I → Blocks} {init : I → Local}
    {last : I → Config} {len : I → Nat} {jobs : I → List Job} {js : List Job}
    {D : Fams} {b : Book} {g : Ctx} {σ : UK3.Sub} {r : Rho} {c : Config}
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (stock : Stock D.sig b g σ r (bill js) (readSet js))
    {ids : List I} (cover : ∀ j, j ∈ ids) (perm : js.Perm (ids.flatMap jobs))
    (run : Running s code init (fun j => entry a r (jobs j) (starts j)) last len)
    (caller : Live.Sound c s) (track : Owner.Tracks s h L) (mem : Has s p) :
    (Running (Live.release s p) code init (fun j => entry a r (jobs j) (starts j)) last len ∧
      Live.Sound c (Live.release s p) ∧
      Owner.Tracks (Live.release s p) (Research.Ownership.free h p)
        (Research.Ownership.put L p none)) ↔
    ((∀ k, ¬ Lifetime.Via a b σ r (readSet js) k p) ∧ ¬ Live.Visible c p) := by
  obtain ⟨_,_,_,post,_⟩ := Uniqueness.freeOne run.sorted track mem
  rw [SharedHeap.detachIff run (run.sorted.bound mem.choose_spec),Live.releaseIff caller]
  rw [← not_exists,groupRoots all stock cover perm starts,not_exists]
  simp [post]

-- One step at the boundary. next counts logical introductions, p is a
-- physical address. Only the logical store is required to be sorted.
def atAddr (p : Nat) : Storage Store :=
  ⟨fun _ => p,fun t => insertAt t p,fun t => get t.rows⟩

def opens : Op → Bool
  | .app | .split .. | .elim .. => true
  | _ => false

def deliver (s : Store) (p : Nat) (bs : Blocks) (i : Inputs)
    (args rest : Stack) (ops : List Op) : Option (Arena.Frame Store) := do
  guard (args.length == ((modes i).filter YutaUsage.Grant.live).length)
  if ops.head?.any opens then
    openRow s bs (← ops.head?) ops.tail rest (kind i,fields args (modes i))
  else
    guard (get s.rows p).isNone
    step (atAddr p) bs ⟨s,args ++ rest,instruction i :: ops⟩

variable {i : Inputs}

-- Exact for any store, including after deleting an arbitrary set of rows.
theorem sameRoots
    (len : args.length = ((modes i).filter YutaUsage.Grant.live).length)
    (use : Model.Use bs op (kind i) (fields args (modes i)) rest ys body) (v : Value) :
    v ∈ vals ys ↔ v ∈ vals (args ++ rest) := by
  have paint : vals (fields args (modes i)) = vals args := paint_vals len
  generalize kind i = k at use
  generalize fields args (modes i) = xs at use paint
  unfold vals at *
  cases use <;> simp [paint,or_left_comm]

theorem sameLife
    (len : args.length = ((modes i).filter YutaUsage.Grant.live).length)
    (use : Model.Use bs op (kind i) (fields args (modes i)) rest ys body) :
    Live.Sound ⟨a,ys,body ++ ops⟩ s ↔ Live.Sound ⟨a,args ++ rest,instruction i :: op :: ops⟩ s := by
  simp only [Live.Sound,Live.Holds,sameRoots len use]

theorem direct (p : Nat) (ops : List Op)
    (len : args.length = ((modes i).filter YutaUsage.Grant.live).length)
    (use : Model.Use bs op (kind i) (fields args (modes i)) rest ys body)
    (ok : Live.Sound ⟨a,args ++ rest,instruction i :: op :: ops⟩ s) :
    deliver s p bs i args rest (op :: ops) = some ⟨s,ys,body ++ ops⟩ ∧
    Live.Sound ⟨a,ys,body ++ ops⟩ s ∧
    (step sparse bs ⟨s,args ++ rest,instruction i :: op :: ops⟩).bind (step sparse bs) =
      some ⟨Pop.push s (kind i,fields args (modes i)),ys,body ++ ops⟩ := by
  refine ⟨?_,?_,build_use s bs ops i len use⟩
  · have yes : opens op = true := by
      generalize kind i = k at use
      cases use <;> rfl
    simp [deliver,len,yes,guard]
    generalize kind i = k at *
    generalize fields args (modes i) = fs at *
    cases use <;> simp [openRow,view,CommonStep.reduce, *]
  · exact (sameLife len use).mpr ok

-- Agreement on the entire old store and the new row. Old holes need
-- not be represented. No new row may be addressed as an old one.
def loc (n p j : Nat) := if j = n then p else j

theorem destination (bs : Blocks)
    (len : args.length = ((modes i).filter YutaUsage.Grant.live).length)
    (later : ops.head?.any opens = false) (empty : get s.rows p = none)
    (sorted : Sorted s.next s.rows) (track : Owner.Tracks s h L) :
    let x := (kind i,fields args (modes i))
    let t := (atAddr p).push s x
    deliver s p bs i args rest ops = some ⟨t,⟨linear,.ptr p⟩::rest,ops⟩ ∧
    (∀ j, Has s j → loc s.next p j = j ∧ j ≠ p) ∧
    (∀ j, Has (Pop.push s x) j →
      get t.rows (loc s.next p j) = get (Pop.push s x).rows j) ∧
    ∃ h' L', Research.Ownership.alloc h L p s.next = some (h',L') ∧
      Owner.Tracks t h' L' ∧ L' p = some (h p).gen ∧
      ∀ j, j ≠ p → h' j = h j ∧ L' j = L j := by
  intro x t
  refine ⟨?_,?_,?_,?_⟩
  · simp [deliver,guard,len,later,empty,build_step (atAddr p) bs s ops rest i len]
    exact ⟨rfl,rfl⟩
  · rintro j ⟨y,hit⟩
    exact ⟨by simp [loc,Nat.ne_of_lt (sorted.bound hit)],by rintro rfl; rw [empty] at hit; contradiction⟩
  · rintro j ⟨y,hit⟩
    by_cases eq : s.next = j
    · subst j; simp [t,atAddr,insertAt,loc,Pop.push,Pop.get]
    · simp only [Pop.push,Pop.insertAt,Pop.get,ite_eq_right eq] at hit
      have ne : p ≠ j := by rintro rfl; rw [empty] at hit; contradiction
      simp [t,atAddr,insertAt,loc,Pop.push,Pop.get,eq,Ne.symm eq,ne]
  · exact Owner.allocateAt track empty x

-- Recycle a dead address immediately. The input slots may still refer to
-- any of its children. The ticket for the former generation cannot survive.
theorem recycle
    (len : args.length = ((modes i).filter YutaUsage.Grant.live).length)
    (later : ops.head?.any opens = false)
    (ok : Live.Sound ⟨a,args ++ rest,instruction i :: ops⟩ s)
    (dead : ¬ Flow.ReadsAt a (args ++ rest) p)
    (track : Owner.Tracks s h L) (mem : Has s p) :
    let u := Live.release s p
    let t := (atAddr p).push u (kind i,fields args (modes i))
    Live.Sound ⟨a,args ++ rest,instruction i :: ops⟩ u ∧
    deliver u p bs i args rest ops = some ⟨t,⟨linear,.ptr p⟩::rest,ops⟩ ∧
    ∃ g h' L', L p = some g ∧ L' p = some (g+1) ∧ Owner.Tracks t h' L' ∧
      ∀ j, j ≠ p → h' j = h j ∧ L' j = L j := by
  intro u t
  have ord := (Live.iff_reads.mp ok).1
  obtain ⟨g,old,_,post,gen,_⟩ := Uniqueness.freeOne ord track mem
  obtain ⟨run,_,_,h',L',_,tracked,own,keep⟩ :=
    destination (rest := rest) bs len later (s := u) (p := p)
      (Live.removed ord p) (Live.removeSorted ord p) post
  refine ⟨(Live.releaseIff ok).mpr dead,run,g,h',L',old,own.trans (congrArg some gen),
    tracked,fun j ne => ?_⟩
  simpa [Research.Ownership.free,Research.Ownership.put,ne,Ne.symm ne] using keep j ne

#print axioms cut
#print axioms sameLife
#print axioms direct
#print axioms destination
#print axioms recycle
end ContextPlace
