import Yuta.Surface.Incremental.Replay
import Yuta.Surface.Parse
import Yuta.Surface.Choose

namespace Surface.Incremental

abbrev Files := List (String × String)
def parseFile (file : String × String) := parse file.1 file.2

structure Parsed where
  modules : Err (List Module)
  rows : List (Entry parseFile)
  parsed : Nat
  probes : Nat

def read : Files → Err (List Module)
  | [] => .ok []
  | f::fs => do
    let ms ← parseFile f
    return ms ++ (← read fs)

def scan (old : List (Entry parseFile)) : Files → Parsed
  | [] => ⟨.ok [],[],0,0⟩
  | f::fs =>
    let a := lookup parseFile old.head? f
    match e : a.value with
    | .error msg => ⟨.error msg,[],1,1⟩
    | .ok ms =>
      let tail := scan old.tail fs
      ⟨tail.modules.map (ms ++ ·),⟨f,ms,a.valid.trans e⟩ :: tail.rows,
       tail.parsed + if a.hit then 0 else 1,tail.probes + 1⟩

theorem scan_eq (old : List (Entry parseFile)) (fs : Files) :
    (scan old fs).modules = read fs := by
  induction fs generalizing old with
  | nil => rfl
  | cons f fs ih =>
    rw [scan,read]
    dsimp only
    split <;> rename_i h <;> rw [lookup_eq] at h <;> rw [h]
    · rfl
    · simp only [ih]
      cases read fs <;> rfl

theorem scan_bound (old : List (Entry parseFile)) (fs : Files) :
    let s := scan old fs
    s.parsed ≤ s.probes ∧ s.rows.length ≤ s.probes ∧ s.probes ≤ fs.length := by
  induction fs generalizing old with
  | nil => simp [scan]
  | cons f fs ih =>
    specialize ih old.tail
    simp only [scan,List.length_cons]
    split
    · simp
    · simp only [List.length_cons]; split <;> omega

#print axioms scan_eq
#print axioms scan_bound

structure Snapshot where
  modules : List Module
  built : Built
  approved : Approved build modules built
  previous : Option Previous

/-- 成功した二世代を残す。直前の編集を取り消す場合も同じ照合を通る。 -/
structure History where
  bodies : Reread.BodyTable.Rows := {}
  again : Option Again := none
  last : Option Snapshot := none
  older : Option Snapshot := none
  files : List (Entry parseFile) := []
  others : List (Entry Choose.inspect) := []

def Snapshot.rows (s : Snapshot) : Nat :=
  1 + (s.previous.map (fun p => p.rows.length + 1)).getD 0

def History.rows (s : History) : Nat :=
  s.bodies.size + s.files.length + s.others.length + (s.last.map Snapshot.rows).getD 0 +
    (s.older.map Snapshot.rows).getD 0 + (s.again.map (fun a => a.old.size + 1)).getD 0

def History.retain (s : History) : History := if s.rows ≤ 8192 then s else {}

theorem retain_bound (s : History) : s.retain.rows ≤ 8192 := by
  unfold History.retain
  split
  · assumption
  · decide

#print axioms retain_bound

def History.find (s : History) (ms : List Module) : Option ({x : Snapshot // x.modules = ms} × Option Snapshot) :=
  [(s.last,s.older),(s.older,s.last)].findSome? fun (row,other) => row.bind fun x =>
    if h : x.modules = ms then some (⟨x,h⟩,other) else none

structure Candidate (ms : List Module) where
  result : Err Built
  correct : build ms = result
  saved : ∀ b, result = .ok b → Option (PLift (Approved build ms b))

def fresh (ms : List Module) (v : Err Built) (e : build ms = v) : Candidate ms :=
  ⟨v,e,fun _ _ => none⟩

def reuse (s : Snapshot) : Candidate s.modules :=
  ⟨.ok s.built,s.approved.1,fun _ h => some ⟨Except.ok.inj h ▸ s.approved⟩⟩

def finishCached (rows : Reread.BodyTable.Rows) :=
  finishBy (@Reread.cached rows) (Reread.cached_eq rows)

theorem finishCached_eq (rows) : finishCached rows = finishBuild := by
  unfold finishCached finishBuild
  have same (f : List Module → Built → Bool → Err Unit) (e : f = @Reread.everything) :
      finishBy f e = finishBy (@Reread.everything) rfl := by cases e; rfl
  exact same _ _

#print axioms finishCached_eq

def Candidate.finish {ms : List Module} (c : Candidate ms) (b : Built) (h : c.result = .ok b) :
    Err {out // Approved build ms out} :=
  match c.saved b h with
  | some p => .ok ⟨b,p.down⟩
  | none => finishBuild build ms b (c.correct.trans h)

theorem finish_eq {ms : List Module} (c : Candidate ms) (b : Built) (h : c.result = .ok b) :
    c.finish b h = certify build ms := by
  have made := c.correct.trans h
  unfold certify
  split
  · rename_i e; rw [made] at e; contradiction
  · rename_i raw e
    cases Except.ok.inj (e.symm.trans made)
    unfold Candidate.finish
    split
    · rename_i p _
      have ok := p.down
      unfold finishBuild finishBy
      split
      · rename_i e; rw [ok.2.1] at e; contradiction
      · split
        · rename_i e; rw [ok.2.2] at e; contradiction
        · rfl
    · rfl

theorem success {ms : List Module} (c : Candidate ms) (b : Built) (h : c.result = .ok b)
    {out} (ok : c.finish b h = .ok out) : accept ms = .ok out.val := by
  rw [finish_eq] at ok
  unfold accept
  rw [ok]
  rfl

theorem next_build (old : Option Previous) (ms next : List Module) :
    let saved := (split old (oneName ms)).next
    combine (oneName next) (split saved (oneName next)).parts = build next :=
  build_eq _ _

#print axioms finish_eq
#print axioms success
#print axioms next_build
end Surface.Incremental
