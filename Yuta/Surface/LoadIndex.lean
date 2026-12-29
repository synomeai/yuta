import Yuta.Surface.ReadIndex

/-! Queries shared by the two passes over the input. -/
namespace Surface.LoadIndex
open Reread.Index

structure Queries where
  named : String → List Module
  fills : String → String → List Module
  scope : ImportIndex.Checked

def plain (all : List Module) : Queries :=
  ⟨fun k => all.filter (·.name == k),fillersOf all,ImportIndex.plain all⟩

private def provider (m : Module) := (m,m.of.getD "",Thunk.mk fun _ => items m)

@[noinline] private def indexed (all : List Module) : Queries :=
  let byName := groups Module.name all
  let bySpec := groups (·.2.1) (all.map provider)
  ⟨byName.get,fun s x => (bySpec.get s).filterMap fun (m,_,get) =>
    if m.of == some s && (get.get.get x).isSome then some m else none,
   ImportIndex.checked all⟩

theorem indexed_eq (all) : indexed all = plain all := by
  have e : (groups Module.name all).get = fun k => all.filter (·.name == k) :=
    funext (groups_eq _ _)
  unfold indexed plain
  simp only [e,ImportIndex.checked_eq,groups_eq]
  congr 1
  funext s x
  clear e
  unfold fillersOf
  induction all with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : m.of = some s
    · cases j : (itemOf m x).isSome <;>
        simp [provider,h,Thunk.get,items_eq,j] at ih ⊢ <;> exact ih
    · by_cases k : m.of.getD "" = s <;>
        simp [provider,h,k] at ih ⊢ <;> exact ih

def queries (all : List Module) := if all.length < 16 then plain all else indexed all

theorem queries_eq (all) : queries all = plain all := by simp [queries,indexed_eq]

def frequency (xs : List String) : Search Nat :=
  if xs.length < 32 then ⟨fun x => (xs.filter (· == x)).length⟩ else
  let t := Names.counts xs
  ⟨fun x => t.getD x 0⟩

theorem frequency_eq (xs) :
    (frequency xs).get = fun x => (xs.filter (· == x)).length := by
  funext x
  unfold frequency
  split
  · rfl
  · exact (Names.get_count xs x).trans List.count_eq_length_filter

def place (all : List Module) (m : Module) (sight : List String) : Place :=
  {all,home := m,view := Thunk.mk fun _ => sight}

theorem place_eq (all m) : place all m (visible all m) = Place.at all m := by
  unfold place Place.at
  congr 1
  apply Subtype.ext
  exact (place all m (visible all m)).locals.property

def prepare (w : World) : World :=
  if w.types.length < 32 then w else
  let idx := groups Prod.fst w.types
  {w with typeBy := ⟨fun x => (idx.get x).head?,by
    funext x
    rw [groups_eq,List.head?_filter]⟩}

theorem prepare_eq (w) : prepare w = w := by
  unfold prepare
  split
  · rfl
  · exact World.sameTypes w _ _ rfl

private def table (fns : List (String × FnEntry)) : {f // f = sources fns} :=
  if fns.length < 32 then ⟨_,rfl⟩ else
  let m := Names.index fns
  ⟨sourceIndex (fun k => m[k]?.map FnEntry.sourceOnly) (Thunk.mk fun _ => fns.map Prod.fst) true,by
    simp [m,Names.index_eq,sources,sourceIndex]
    exact Quot.sound trivial⟩

/-- Intermediate worlds may be extended again before the first lookup. -/
def joined (xs : List (String × FnEntry)) : {f // f = sources xs} := ⟨_,rfl⟩

private def delayed (xs : List (String × FnEntry)) : {f // f = sources xs} :=
  let m := Thunk.mk fun _ => Names.index xs
  ⟨sourceIndex (fun k => m.get[k]?.map FnEntry.sourceOnly) (Thunk.mk fun _ => xs.map Prod.fst) true,by
    simp [m,Thunk.get,Names.index_eq,sources,sourceIndex]
    exact Quot.sound trivial⟩

@[csimp] theorem joined_eq : @joined = @delayed := by
  funext xs
  exact Subtype.ext (delayed xs).property.symm

def functions (w : World) := {w with bySource := table w.fns}

theorem functions_eq (w) : functions w = w := by
  unfold functions
  rw [show table w.fns = w.bySource from Subtype.ext ((table _).property.trans w.bySource.property.symm)]
  cases w; rfl

def entries (fns : List (String × FnEntry)) (ks : List String) :=
  ks.filterMap fun k => (fns.lookup k).map (k,·)

private def retrieve (fns : List (String × FnEntry)) (ks : List String) :=
  if fns.length < 32 then entries fns ks else
  let table := Names.index fns
  ks.filterMap fun k => table[k]?.map (k,·)

@[csimp] theorem entries_eq : @entries = @retrieve := by
  funext fns ks
  simp [retrieve,Names.index_eq,entries]

end Surface.LoadIndex
