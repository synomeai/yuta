import Tests.Case

/- B2.2f. Relocate an actual B2.2 eliminator, including its proof and
   emitted program, along a certified inclusion of declaration tables. -/
namespace ExtWorld
open YutaCore YutaUsage YutaCore.Family YutaCore.Case YutaRun YutaRun.Case

structure Emb (t u : Table) where
  key : Key t → Key u
  inject : ∀ i j, key i = key j → i = j
  stable : ∀ i, decl (key i) = decl i

variable {t u v : Table}
def identity (t : Table) : Emb t t := ⟨id,fun _ _ e => e,fun _ => rfl⟩
def seq (f : Emb t u) (g : Emb u v) : Emb t v :=
  ⟨g.key ∘ f.key,fun _ _ e => f.inject _ _ (g.inject _ _ e),
   fun i => (g.stable _).trans (f.stable i)⟩

-- New entries are sealed before extension. Existing references are
-- not re-resolved by name. No decidable equality of Decl is assumed.
def append (t u : Table) : Table where
  entries := t.entries ++ u.entries
  checked := by
    intro i
    have mem := List.get_mem (t.entries ++ u.entries) i
    rcases List.mem_append.mp mem with a | b
    · obtain ⟨j,h⟩ := List.mem_iff_get.mp a
      rw [← h]; exact t.checked j
    · obtain ⟨j,h⟩ := List.mem_iff_get.mp b
      rw [← h]; exact u.checked j

def left (t u : Table) : Emb t (append t u) where
  key i := ⟨i.val,by simp only [append,List.length_append]; omega⟩
  inject i j e := by have x := congrArg Fin.val e; exact Fin.ext x
  stable i := by simp [decl,append,List.getElem_append_left i.isLt]

def right (t u : Table) : Emb u (append t u) where
  key i := ⟨t.entries.length+i.val,by simp only [append,List.length_append]; omega⟩
  inject i j e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  stable i := by simp [decl,append,List.getElem_append_right]

theorem disjoint (i : Key t) (j : Key u) : (left t u).key i ≠ (right t u).key j := by
  intro e
  have h := congrArg Fin.val e
  change i.val = t.entries.length + j.val at h
  omega

abbrev Pos (d : Decl) := Fin d.constructors.length
abbrev localScope (d : Decl) (g : Fields d.parameters n) (j : Pos d) :=
  extend g (d.constructors.get j).fields

-- Factor out precisely the declaration consulted by the current rules.
structure Artifact (d : Decl) where
  n : Nat
  g : Fields d.parameters n
  motive : (j : Pos d) → Term (d.indices + (localScope d g j).size)
  body : (j : Pos d) → Term (localScope d g j).size
  plan : (j : Pos d) → Plan (localScope d g j).size
  accepted : ∀ j, Accepted (localScope d g j).ctx (body j)
    (sub (Fin.addCases (sub (localScope d g j).input ∘ (d.constructors.get j).result)
      Term.var) (motive j)) (plan j)
  code : Pos d → Code
  emitted : ∀ j, emit (plan j) = some (code j)

def save {h : Header t} {M : Motive h} {e : Elim h M} (p : Program e) :
    Artifact (decl h.family) :=
  ⟨h.count,h.captures,M,fun j => (e.arm j).body,fun j => (e.arm j).plan,
    fun j => (e.arm j).checked,p.code,p.emitted⟩

variable {i : Key t}
def hdr (i : Key t) (a : Artifact (decl i)) : Header t := ⟨i,a.n,a.g⟩
def restore (i : Key t) (a : Artifact (decl i)) : Elim (hdr i a) a.motive :=
  ⟨.pass .linear,rfl,fun j => ⟨a.body j,a.plan j,a.accepted j⟩⟩
def program (i : Key t) (a : Artifact (decl i)) : Program (restore i a) :=
  ⟨a.code,a.emitted⟩

def move (f : Emb t u) (i : Key t) (a : Artifact (decl i)) : Artifact (decl (f.key i)) :=
  (f.stable i).symm ▸ a

theorem stages (f : Emb t u) (g : Emb u v) (a : Artifact (decl i)) :
    move g (f.key i) (move f i a) = move (seq f g) i a := by
  have aux {d b c : Decl} (x : d = b) (y : b = c) (z : Artifact d) :
      (y ▸ (x ▸ z : Artifact b) : Artifact c) = (x.trans y ▸ z) := by
    cases x; cases y; rfl
  exact aux (f.stable i).symm (g.stable (f.key i)).symm a

def image {d : Decl} (a : Artifact d) := List.ofFn a.code
theorem stableImage (f : Emb t u) (i : Key t) (a : Artifact (decl i)) :
    image (move f i a) = image a := by
  have aux {d d' : Decl} (e : d = d') (b : Artifact d) :
      image (d := d') (e ▸ b) = image b := by cases e; rfl
  exact aux (f.stable i).symm a

-- Same terminal behavior for a fixed frame, including faults and
-- exhaustion. A runtime packet itself still belongs to its own table.
theorem replay {h : Header t} {M : Motive h} {e : Elim h M} (p : Program e)
    (f : Emb t u) (x : Packet h) (fuel : Nat) :
    let j := f.key h.family
    let a := move f h.family (save p)
    ∃ k : Slot (hdr j a), k.val = x.slot.val ∧
      eval fuel x.frame ((program j a).code k) = dispatch fuel p x := by
  have aux {d b : Decl} (w : d = b) (a : Artifact d) (l : Pos d) :
      ∃ k : Pos b, k.val = l.val ∧ (w ▸ a : Artifact b).code k = a.code l := by
    cases w; exact ⟨l,rfl,rfl⟩
  obtain ⟨k,v,c⟩ := aux (f.stable h.family).symm (save p) x.slot
  exact ⟨k,v,congrArg (eval fuel x.frame) c⟩

-- Two separately valid extensions can split a shared dependency.
-- An explicit commuting square on shared keys is essential.
example (t : Table) (i : Key t) :
    decl ((left t t).key i) = decl ((right t t).key i) ∧
    (left t t).key i ≠ (right t t).key i :=
  ⟨((left t t).stable i).trans ((right t t).stable i).symm, disjoint i i⟩

def agrees (baseA : Emb t u) (baseB : Emb t v) {z : Table}
    (a : Emb u z) (b : Emb v z) := ∀ k, a.key (baseA.key k) = b.key (baseB.key k)

theorem agreements {z w : Table} {baseA : Emb t u} {baseB : Emb t v}
    {a : Emb u z} {b : Emb v z} (f : Emb z w) :
    agrees baseA baseB (seq a f) (seq b f) ↔ agrees baseA baseB a b :=
  ⟨fun h k => f.inject _ _ (h k),fun h k => congrArg f.key (h k)⟩

-- An ordinary closed extra family, assembled with the production checker.
-- Move the old elimination behind it, then compile the transported eliminator
-- in the relocated table and execute a fresh packet.
def demo : E Bool := do
  let ⟨t,h⟩ ← Tests.Case.header
  let M ← (YutaCheck.Case.motive h Tests.Case.result).mapError reprStr
  let e ← (YutaCheck.Case.check 32 Tests.Case.lin M [Tests.Case.ok,Tests.Case.refuse]).mapError reprStr
  let p ← compile e
  let boolD : Decl := ⟨0,0,Fin.elim0,[⟨0,.base,Fin.elim0⟩,⟨0,.base,Fin.elim0⟩]⟩
  let extra ← (YutaCheck.Family.buildTable 32 [boolD]).mapError reprStr
  let f := right extra t
  let j := f.key h.family
  let a := move f h.family (save p)
  let restored := restore j a
  let p' ← compile restored
  let g := Ctx.bind (.bind (params 1) (.pass .linear) (.var 0)) (.pass .linear) (.var 1)
  let w ← (YutaCheck.context 32 g).mapError reprStr
  let I : ModuleBoundary.Interface := ⟨3,g,w.down.1,w.down.2⟩
  let call ← (ModuleBoundary.Case.bind 32 I restored j.val 0 [.var 2,.var 1] [.var 0]).mapError reprStr
  let .error .origin := ModuleBoundary.Case.bind 32 I restored h.family.val 0 [.var 2,.var 1] [.var 0]
    | throw "stale key"
  let pkt ← prepare 32 [.atom .left 9,.atom .request 77,.absent] call
  let .pair (.atom .left 9) (.atom .request 77) ← dispatch 32 p' pkt | throw "output"
  return j.val == 1 && List.ofFn p'.code == List.ofFn p.code

#guard demo.toOption == some true

end ExtWorld
