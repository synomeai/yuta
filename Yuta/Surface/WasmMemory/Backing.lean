import Yuta.Surface.WasmMemory.Forest
namespace Surface.Wasm.Memory.Path

variable {h t : Heap} {ns : Bank} {x : Cell} {p n q k : Nat} {g : Grow} {xs : List Nat}

def removeAt (ns : Bank) (p : Nat) := ns.filter (fun z => z.ptr != p)
def freshCell (p gen : Nat) (xs : List Nat) : Cell := ⟨p,gen,true,xs.map word⟩

theorem Backed.filter (b : Backed h ns) (pred : Cell → Bool) : Backed h (ns.filter pred) :=
  ⟨b.unique.sublist (List.filter_sublist.map _),fun x m => b.valid x (List.mem_filter.mp m).1⟩

theorem Backed.park (b : Backed h ns) (good : Good h) (own : Owned h p n) :
    Backed (push h p n) (removeAt ns p) := by
  refine ⟨(b.filter _).unique,?_⟩
  intro x m
  obtain ⟨m,ne⟩ := List.mem_filter.mp m
  have ne : x.ptr ≠ p := by simpa using ne
  obtain ⟨⟨pos,w,f⟩,e,o,words⟩ := b.valid x m
  refine ⟨⟨pos,w,?_⟩,e,o,?_⟩
  · simp only [push,put]
    split
    · next eq => subst n; simp [ne,f]
    · exact f
  · intro i v d
    rw [← words i v d]
    have lt : i < x.width := (List.getElem?_eq_some_iff.mp d).choose
    apply put_ne
    have a := own.1.1
    have u := own.1.2.1
    rw [(slot_range good w lt).1,good.address (p := p) (by omega)]
    have sep := good.separate x.ptr p (by omega) (by omega) ne
    unfold Apart at sep
    omega

theorem reserve_old {eligible : Bool} (good : Good h) (live : Live h q k)
    (d : (if eligible && n ∈ h.sizes then spend h n g else alloc h n g) = .ok t p) :
    Live t q k ∧ t.epoch q = h.epoch q := by
  obtain ⟨pos,w,f⟩ := live
  rcases reserve_cases d with ⟨_,rfl,rfl⟩ | ⟨tail,head,rfl⟩
  · exact ⟨⟨pos,(good.old (by omega : 0 < h.width q)).trans w,f⟩,rfl⟩
  have ne : q ≠ p := by
    rintro rfl
    have m : q ∈ h.free n := by simp [head]
    exact f (by rwa [← w,(good.listed n q m).2.2.1])
  refine ⟨⟨pos,w,?_⟩,put_ne ne _ _⟩
  simp only [takeHead,put]
  split
  · next e => subst n; exact fun m => f (List.mem_of_mem_tail m)
  · exact f

theorem make_old {eligible : Bool} (good : Good h) (live : Live h q k)
    (e : make h eligible xs g = .ok t p) : Live t q k ∧ t.epoch q = h.epoch q := by
  obtain ⟨u,d,_,rfl⟩ := make_inv e
  exact reserve_old (t := u) good live d

theorem Backed.make {eligible : Bool} (b : Backed h ns) (good : Good h)
    (e : Memory.make h eligible xs g = .ok t p) (a : Made h xs (.ok t p)) :
    Backed t (freshCell p (t.epoch p) xs :: ns) := by
  have ⟨fresh,_,mem,_,_⟩ := a
  have frame := (make_frame good e).2
  constructor
  · refine List.nodup_cons.mpr ⟨?_,b.unique⟩
    intro m
    obtain ⟨y,m,eq⟩ := List.mem_map.mp m
    change y.ptr = p at eq
    have sep := fresh.2.2.1 _ _ (b.valid y m).live
    have := (b.valid y m).live.1
    have := fresh.2.1.1.1
    unfold Apart at sep
    omega
  · intro y m
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨by simpa [Cell.width,freshCell] using fresh.2.1.1,rfl,
        fun _ _ => fresh.2.1.2,?_⟩
      intro i w d
      simp only [freshCell,List.getElem?_map] at d
      obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp d
      rw [mem]
      simpa [freshCell] using stores_at h.mem p 0 at_
    · have r := b.valid y m
      obtain ⟨l,ep⟩ := make_old good r.live e
      refine ⟨l,r.gen.trans ep.symm,?_,?_⟩
      · rw [frame.entry,frame.ext]; exact r.internal
      · intro i w d
        have lt : i < y.width := (List.getElem?_eq_some_iff.mp d).choose
        exact (made_preserves good a r.live lt).trans (r.words i w d)

end Surface.Wasm.Memory.Path
