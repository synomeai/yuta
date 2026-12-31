import Yuta.Surface.Resolution

/-! The resolved declaration is determined by the provider and local name,
even when the two references come from different modules or use different spellings. -/
namespace Recovered.Provider
open Surface Surface.Meaning

/-- The two scans in `named` both select the first successful item. -/
private theorem firstPick {α β : Type} (pick : α → Option β) (xs : List α) :
    ((xs.find? fun i => (pick i).isSome).bind pick) = xs.findSome? pick := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : pick x <;> simp [List.find?, List.findSome?, h, ih]

private def FirstIn (all : List Spec) (m : String) (g : FnDecl) :=
  ∃ n ∈ all, n.name = m ∧ n.items.findSome? (fnItem g.name) = some g

private theorem firstName {xs : List Item} {x : String} {g : FnDecl}
    (h : xs.findSome? (fnItem x) = some g) :
    g.name = x := by
  rw [← firstPick] at h
  obtain ⟨i,_,e⟩ := Option.bind_eq_some_iff.mp h
  cases i <;> simp [fnItem] at e
  obtain ⟨name, rfl⟩ := e
  exact name

private theorem located {all : List Spec} {m : Spec} {x : String} {g : FnDecl}
    (mem : m ∈ all) (h : m.items.findSome? (fnItem (bare m.name x)) = some g) :
    FirstIn all m.name g ∧ (x.contains '.' = false → g.name = x) := by
  have eq := firstName h
  refine ⟨⟨m, mem, rfl, by rwa [eq]⟩, fun plain => ?_⟩
  simpa [bare, plain] using eq

private theorem namedFirst {all home x m g} (h : named all home x fnItem = some (m,g)) :
    FirstIn all m g ∧ (x.contains '.' = false → g.name = x) := by
  unfold named at h
  obtain ⟨n,q,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    have eq := eq_of_beq (List.find?_some (p := fun n : Spec => n.name == home) q)
    subst home
    exact located (List.mem_of_find?_eq_some q) e
  · obtain ⟨⟨p,b,d⟩,mem,r⟩ := List.mem_filterMap.mp (onlyMem h)
    dsimp only at r
    split at r
    · contradiction
    cases r
    obtain ⟨k,_,s⟩ := List.mem_filterMap.mp mem
    obtain ⟨u,w,s⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨i,f,s⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨a,e,s⟩ := Option.bind_eq_some_iff.mp s
    cases s
    have eq := eq_of_beq (List.find?_some (p := fun n : Spec => n.name == k) w)
    subst k
    apply located (List.mem_of_find?_eq_some w)
    rw [← firstPick,f]
    exact e

/-- A hole redirects lookup to its filler. It never resumes the scan of
the same module after a bodyless declaration. -/
private theorem bodyFirst {all home x m g} (h : Meaning.body all home x = some (m,g)) :
    FirstIn all m g ∧ (x.contains '.' = false → g.name = x) := by
  unfold Meaning.body at h
  obtain ⟨⟨k,d⟩,q,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; exact namedFirst q
  · unfold filler at h
    obtain ⟨n,mem,e⟩ := List.mem_filterMap.mp (onlyMem h)
    split at e
    · obtain ⟨a,h,r⟩ := Option.map_eq_some_iff.mp e
      cases r
      have eq := firstName h
      exact ⟨⟨n,mem,rfl,by rwa [eq]⟩, fun plain => eq.trans ((namedFirst q).2 plain)⟩
    · contradiction

theorem bodyOne {all : List Spec} (one : (all.map (·.name)).Nodup) {a b x y m g g'}
    (h : Meaning.body all a x = some (m,g)) (h' : Meaning.body all b y = some (m,g'))
    (key : g.name = g'.name) : g = g' := by
  obtain ⟨n,hn,e,r⟩ := (bodyFirst h).1
  obtain ⟨p,hp,f,s⟩ := (bodyFirst h').1
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hn
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
  have ij : i = j := one.getElem_inj (hi := by simpa) (hj := by simpa) |>.mp
    (by simpa only [List.getElem_map] using e.trans f.symm)
  subst j
  rw [key] at r
  exact Option.some.inj (r.symm.trans s)


/-- For an unqualified query the local names automatically agree. -/
theorem plainOne {all : List Spec} (one : (all.map (·.name)).Nodup) {a b x m g g'}
    (h : Meaning.body all a x = some (m,g)) (h' : Meaning.body all b x = some (m,g'))
    (plain : x.contains '.' = false) : g = g' :=
  bodyOne one h h' (((bodyFirst h).2 plain).trans ((bodyFirst h').2 plain).symm)

/-- A spelling with a dot may refer to two local names in the same provider.
This concerns unconstrained syntax trees, not parser-accepted declarations. -/
theorem dotted :
    ∃ (ms : List Spec) (g g' : FnDecl), (ms.map (·.name)).Nodup ∧
      Meaning.body ms "A" "A.x" = some ("B", g) ∧
      Meaning.body ms "B" "A.x" = some ("B", g') ∧ g.name ≠ g'.name := by
  let hole : FnDecl := {pos := {}, name := "x", law := false, out := none, body := none}
  let f : FnDecl := {hole with body := some (.name {} "v" [])}
  let g : FnDecl := {f with name := "A.x"}
  let a : Spec := {pos := {}, name := "A", items := [.fn hole]}
  let b : Spec := {pos := {}, name := "B", of := some "A", items := [.fn f, .fn g]}
  refine ⟨[a,b], f, g, ?_, ?_, ?_, ?_⟩
  · change ["A","B"].Nodup
    decide
  · have ba : bare "A" "A.x" = "x" := by simp [bare, String.contains_char_eq]
    simp only [Meaning.body, named, ba]; rfl
  · have bb : bare "B" "A.x" = "A.x" := by simp [bare, String.contains_char_eq, List.isPrefixOf_iff_prefix]
    simp only [Meaning.body, named, bb]; rfl
  · exact show "x" ≠ "A.x" by decide

#print axioms dotted
#print axioms plainOne
#print axioms bodyOne
end Recovered.Provider
