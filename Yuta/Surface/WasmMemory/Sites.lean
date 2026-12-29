import Yuta.Surface.WasmMemory.Execute

namespace Surface.Wasm.Memory.Path
open Pool

def findSite (ss : List ParkSite) (a : ParkSite) :=
  ss.find? fun b => b.tag == a.tag && b.root == a.root

-- The two loops are definitionally the ones in Pool.validate.
def insertSite (e : Event) (ss : List ParkSite) : Test (ForInStep (List ParkSite)) := do
  match e with
  | .openCell a =>
    match findSite ss a with
    | some b =>
      if a.widths == b.widths then pure (.yield ss)
      else do
        throw Reason.layout
        pure (.yield ss)
    | _ => pure (.yield (a::ss))
  | _ => pure (.yield ss)

def collect (es : List Event) (ss : List ParkSite) : Test (ForInStep (List ParkSite)) := do
  let next ← forIn es ss insertSite
  pure (.yield next)

def Gather (logs : List (List Event)) : Test (List ParkSite) :=
  forIn logs [] collect

theorem validate_inv {logs : List (List Event)} {c : Certificate}
    (e : validate logs = .ok c) : c.logs = logs ∧ Gather logs = .ok c.plan.sites := by
  unfold validate at e
  generalize g : Gather logs = x
  unfold Gather collect insertSite findSite at g
  dsimp only at e
  erw [g] at e
  cases x with
  | error => contradiction
  | ok ss =>
    have reduce : ∀ f : List ParkSite → Test Certificate, (Except.ok ss >>= f) = f ss := fun _ => rfl
    rw [reduce] at e
    split at e
    · split at e
      · split at e
        · contradiction
        · cases e; exact ⟨rfl,rfl⟩
      · contradiction
    · contradiction

def Covers (old new : List ParkSite) := ∀ a, findSite old a = some a → findSite new a = some a

theorem add_site {ss : List ParkSite} {a : ParkSite} (d : findSite ss a = none) :
    Covers ss (a::ss) := by
  intro b m
  simp only [findSite,List.find?_cons]
  split
  · next eq =>
      simp at eq
      obtain ⟨a1,a2,a3⟩ := a
      obtain ⟨b1,b2,b3⟩ := b
      simp only at eq
      obtain ⟨rfl,rfl⟩ := eq
      unfold findSite at m d
      simp_all
  · exact m

theorem same_site {ss : List ParkSite} {a b : ParkSite} (d : findSite ss a = some b)
    (w : (a.widths == b.widths) = true) : b = a := by
  have h := List.find?_some d
  simp at h w
  cases a; cases b; simp_all

theorem collect_events {es : List Event} {ss out : List ParkSite}
    (e : forIn es ss insertSite = .ok out) :
    Covers ss out ∧ ∀ a, Event.openCell a ∈ es → findSite out a = some a := by
  induction es generalizing ss with
  | nil =>
    rw [List.forIn_nil] at e
    cases e
    exact ⟨fun _ m => m,by simp⟩
  | cons x es ih =>
    rw [List.forIn_cons] at e
    cases x with
    | put | take | lookAt =>
      obtain ⟨u,v⟩ := ih (ss := ss) e
      exact ⟨u,by simpa using v⟩
    | openCell a =>
      unfold insertSite at e
      dsimp only at e
      cases d : findSite ss a with
      | none =>
        rw [d] at e
        obtain ⟨u,v⟩ := ih (ss := a::ss) e
        refine ⟨fun b m => u b (add_site d b m),?_⟩
        intro b m
        rcases List.mem_cons.mp m with eq | m
        · cases eq; apply u; simp [findSite]
        · exact v b m
      | some b =>
        rw [d] at e
        by_cases w : (a.widths == b.widths) = true
        · have eq := same_site d w
          subst b
          simp only [w,↓reduceIte] at e
          obtain ⟨u,v⟩ := ih (ss := ss) e
          refine ⟨u,?_⟩
          intro b m
          rcases List.mem_cons.mp m with eq | m
          · cases eq; exact u _ d
          · exact v b m
        · simp only [w] at e
          contradiction

theorem collect_logs {logs : List (List Event)} {ss out : List ParkSite}
    (e : forIn logs ss collect = .ok out) :
    Covers ss out ∧ ∀ es ∈ logs, ∀ a, Event.openCell a ∈ es → findSite out a = some a := by
  induction logs generalizing ss with
  | nil =>
    rw [List.forIn_nil] at e
    cases e
    exact ⟨fun _ m => m,by simp⟩
  | cons es logs ih =>
    rw [List.forIn_cons] at e
    unfold collect at e
    cases d : forIn es ss insertSite with
    | error => rw [d] at e; contradiction
    | ok mid =>
      rw [d] at e
      obtain ⟨first,hit⟩ := collect_events d
      obtain ⟨rest,hits⟩ := ih (ss := mid) e
      refine ⟨fun a m => rest a (first a m),?_⟩
      intro xs m a b
      rcases List.mem_cons.mp m with rfl | m
      · exact rest a (hit a b)
      · exact hits xs m a b

theorem validate_site {logs : List (List Event)} {c : Certificate}
    (e : validate logs = .ok c) {es : List Event} (m : es ∈ c.logs)
    {a : ParkSite} (b : Event.openCell a ∈ es) :
    findSite c.plan.sites a = some a ∧ widths c.plan a.tag a.root = a.widths := by
  obtain ⟨eq,g⟩ := validate_inv e
  rw [eq] at m
  have d := (collect_logs g).2 es m a b
  exact ⟨d,by unfold widths; unfold findSite at d; rw [d]; rfl⟩

end Surface.Wasm.Memory.Path
