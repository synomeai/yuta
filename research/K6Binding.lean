import research.K6

namespace Research.K6.BindingTime
open Yuta.K2 K5 Linked Ownership Buffer Yuta.K2.Conv.Strategy

-- Each intervening request releases its own successful allocation immediately.
def probes {k : Nat} (x : Arg) (next : Program Arg k) : List Nat → Program Arg k
  | [] => next
  | v :: vs =>
    let rest := probes x next vs
    .alloc x v (.free rest) rest

-- bind the reply now, open the saved result after the probes
def bound (x : Arg) (n : Nat) (vs : List Nat) : Program Arg 0 :=
  .alloc x n (probes x (.free .ret) vs) (probes x .ret vs)

-- save an unexecuted request, force it once at the point of use
def suspended (x : Arg) (n : Nat) (vs : List Nat) : Program Arg 0 :=
  probes x (scratch x n) vs

-- Model a host let whose RHS is an operation. K2 itself has no such let.
def implicitLet : Policy → Arg → Nat → List Nat → Program Arg 0
  | .value => bound
  | .name => suspended

variable {b : Provider} {x : Arg} {n : Nat} {vs : List Nat} {s : Policy}

def denials (b : Provider) (p : Nat) (vs : List Nat) : List Event :=
  vs.map fun v => .alloc b p v none

theorem occupied {k : Nat} {a : Packet (k+1)} {z : Nat} (law : Laws .available b)
    (busy : (a.heap (address x)).value = some z) (next : Program Arg k)
    (run : exec b address next a = some (tr,out)) :
    exec b address (probes x next vs) a =
      some (denials b (address x) vs ++ tr,out) := by
  induction vs with
  | nil => exact run
  | cons v vs ih =>
    have denied : request b a (address x) v = .denied a := by
      rw [(law.alloc a _ v).resolve_right (by simp)]
      simp [grant,alloc,busy]
    simp only [probes,exec,denied,ih]
    rfl

-- A stored value carries the data and slot justification, no allocation program.
def readTwice {a p} (q : Parcel a p) := (q.1,(repack q).2.bytes.size)

theorem saved (img : Image .available b s (bound x n vs))
    {a : Packet 1} {f} (h : Backed (ctx 0) a f) (vacant : (a.heap (address x)).value = none)
    (bytes : Vector UInt8 n) :
    ∃ d : Packet 2, ∃ q : Parcel d (address x),
      request b a (address x) n = .granted d ∧
      readTwice q = (n,n) ∧
      (∃ buf : Owned d (address x) n, q = ⟨n,buf⟩ ∧ buf.bytes = bytes) ∧
      img.run a = some (.alloc b (address x) n (some (d.slots 0)) ::
        (denials b (address x) vs ++ [.free b (d.slots 0)]),pop d) ∧
      (pop d).slots = a.slots ∧ (pop d).localRights (address x) = none ∧
      ((pop d).heap (address x)).gen = (a.heap (address x)).gen + 1 := by
  have law : Laws .available b := img.binding.selected ▸ img.binding.laws
  have post := deliver law h (address x) bytes
  rw [img.agrees,bound,exec]
  cases e : request b a (address x) n with
  | denied old =>
    rw [e] at post
    have busy := post.2
    simp [vacant] at busy
  | granted d =>
    rw [e] at post
    obtain ⟨buf,data,release,slots,rights,gen⟩ := post
    refine ⟨d,⟨n,buf⟩,rfl,rfl,⟨buf,rfl,data⟩,?_,slots,rights,gen⟩
    have finish : exec b address (.free .ret) d =
        some ([.free b (d.slots 0)],pop d) := by simp [exec,release,recordEvent]
    simp only [occupied (vs := vs) (x := x) law buf.size _ finish]
    rfl

theorem refused (img : Image .available b s (bound x n vs))
    {a : Packet 1} {z} (busy : (a.heap (address x)).value = some z) :
    img.run a = some (denials b (address x) (n :: vs),a) := by
  have law : Laws .available b := img.binding.selected ▸ img.binding.laws
  have denied : request b a (address x) n = .denied a := by
    rw [(law.alloc a _ n).resolve_right (by simp)]
    simp [grant,alloc,busy]
  rw [img.agrees,bound,exec,denied]
  have finish : exec b address .ret a = some ([],a) := rfl
  simp only [occupied (vs := vs) (x := x) law busy _ finish,List.append_nil]
  rfl

theorem strategyIndependent {t : Program Arg 0} (i : Image .available b .name t)
    (j : Image .available b .value t) (a : Packet 1) : i.run a = j.run a := by
  rw [i.agrees,j.agrees]

-- Reopen the saved parcel after a successful, state-changing scratch operation.
-- The second request may change the world, but must preserve the saved footprint.
def finish (b : Provider) {a p} (q : Parcel a p) :=
  (dropHead b a (a.slots 0)).map fun out => (readTwice q,q.2.bytes.toArray,out)

theorem acrossScratch {a : Packet 2} {f p r v} {d : Packet 3}
    (law : Laws .available b) (h : Backed (ctx 1) a f) (q : Parcel a p)
    (got : request b a r v = .granted d) :
    r ≠ p ∧ dropHead b d (d.slots 0) = some (pop d) ∧
    ((pop d).heap r).gen = (a.heap r).gen + 1 ∧
    ∃ next : Parcel (pop d) p,
      (pop d).slots 0 = a.slots 0 ∧
      finish b next = some (readTwice q,q.2.bytes.toArray,pop (pop d)) ∧
      Backed (ctx 0) (pop (pop d)) f := by
  have post := grantOK h (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) r v
  rw [← (law.alloc a r v).resolve_right (by simp),got] at post
  obtain ⟨valid,head,tail,_,other,_⟩ := post
  have apart : r ≠ p := by
    intro eq
    have clash : (d.slots 0).addr = (d.slots (0 : Fin 2).succ).addr := by
      rw [head,tail,q.2.head]; exact eq
    exact Fin.succ_ne_zero _ (valid.distinct _ _ clash).symm
  obtain ⟨after,_,gen⟩ := popOK valid
  rw [head] at gen
  have same : (pop d).slots 0 = a.slots 0 := tail 0
  have first : ((pop d).slots 0).addr = p := same ▸ q.2.head
  have size : ((pop d).heap p).value = some q.1 := by
    simp [pop,free,put,head,Ne.symm apart,other p (Ne.symm apart),q.2.size]
  have held := after.holds 0
  rw [first] at held
  let next : Parcel (pop d) p := ⟨q.1,q.2.bytes,first,size,held⟩
  refine ⟨apart,law.release valid,gen,next,same,?_,(popOK (Γ := ctx 0) (A := slotTy) after).1⟩
  unfold finish
  rw [law.release after]
  rfl

end Research.K6.BindingTime
