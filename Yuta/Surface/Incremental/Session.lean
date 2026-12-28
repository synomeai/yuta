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

def functionOf (all : List Module) (w : World) (f : String) : Err (Module × String) := do
  let known := all.filter fun m => w.fns.any fun (k,_) => k == f && k.startsWith (m.name ++ ".") || k == m.name ++ "." ++ f
  let some home := known.head? | throw s!"unknown function {f}"
  if let ks@(_::_::_) := declaring all (known.map (·.name)) f then
    throw s!"{f} is declared in {" and in ".intercalate ks}; write {home.name}.{f}"
  let key := if (f.splitOn ".").length > 1 then f else home.name ++ "." ++ f
  return (home,key)

def idle (w : World) : List String :=
  let before := fun (p q : Pos) => p.file < q.file || p.file == q.file && (p.line < q.line || p.line == q.line && p.col ≤ q.col)
  ((w.rewrites.toList.filterMap fun (p,g) => g.map (p,·)).mergeSort fun a b => before a.1 b.1).map fun (p,g) =>
    s!"warning: {p.show}: this rewrite leaves the goal as it is: {g}"

def arguments (all : List Module) (home : Module) (xs : List String) : Err Unit := do
  for src in xs do
    settled all home {file := "input", line := 1, col := 1} "the input" ((← parseTerm src).resolve (.at all home)).names

/-- 検査後、世界を使うのは警告か一回の呼出しだけ。選択や開いた穴の表示は毎回行う。 -/
def response {p : Builder} {ms : List Module} (b : CheckedWorld p ms) : List String → Err (List String)
  | [] => .ok (idle b.world)
  | f::xs => do
    let (home,key) ← functionOf ms b.world f
    arguments ms home xs
    return [← b.run key xs]

structure Origin where
  modules : List Module
  terms : Hints
  base : Option Declarations

def origin (ms : List Module) (b : Built) : Option Origin := do
  let ms := ms.filter (·.of.isNone)
  guard (ms.any (·.role == .library))
  let w := ((b.parts.find? (·.part.spec.isNone)).map (·.part.world)).getD b.world
  return ⟨ms,hints w,w.base.map fun v => ⟨v.types,v.fns⟩⟩

/-- 世界と構築器は存在証明の中だけに置く。出力は引数も一致した時に限って使える。 -/
structure Receipt where
  modules : List Module
  args : List String
  lines : List String
  source : Option Origin
  valid : ∃ p, ∃ b : CheckedWorld p modules, response b args = .ok lines

theorem Receipt.approved (r : Receipt) :
    ∃ p b, ∃ h : Approved p r.modules b,
      response (release (prepare := p) (all := r.modules) ⟨b,h⟩) r.args = .ok r.lines := by
  obtain ⟨p,⟨w,b,h,rfl⟩,e⟩ := r.valid
  exact ⟨p,b,h,e⟩

#print axioms Receipt.approved

/-- 共通部分を再び使えるのは充足部がある時。唯一の充足部は変更時に必ず作り直す。 -/
def remaining : Option Previous → Option Previous
  | some p => match p.rows with
    | [] => none
    | [_] => some {p with rows := []}
    | _ => some p
  | none => none

structure History where
  memo : Reread.Memo := {}
  previous : Option Previous := none
  recent : List Receipt := []
  files : List (Entry parseFile) := []
  others : List (Entry Choose.inspect) := []

def History.rows (s : History) : Nat :=
  s.memo.size + s.files.length + s.others.length + s.recent.length +
    (s.previous.map (fun p => p.rows.length + 1)).getD 0 +
    (s.recent.map fun r => (r.source.map (fun x => x.terms.size + 1)).getD 0).sum

def History.retain (s : History) : History := if s.rows ≤ 8192 then s else {}

theorem retain_bound (s : History) : s.retain.rows ≤ 8192 := by
  unfold History.retain
  split
  · assumption
  · decide

#print axioms retain_bound

def History.find (s : History) (ms : List Module) (args : List String) :
    Option {r : Receipt // r.modules = ms ∧ r.args = args} :=
  s.recent.findSome? fun r =>
    if h : r.modules = ms ∧ r.args = args then some ⟨r,h⟩ else none

/-- 取り消しの後も、その版を次の編集の起点にする。 -/
def History.touch (s : History) (r : Receipt) : History :=
  {s with recent := r :: (s.recent.filter fun a => !decide (a.modules = r.modules ∧ a.args = r.args)).take 1}

structure Candidate (ms : List Module) where
  result : Err Built
  correct : build ms = result

def finishCached (rows : Reread.Memo) :=
  finishBy (@Reread.cached rows) (Reread.cached_eq rows)

theorem finishCached_eq (rows) : finishCached rows = finishBuild := by
  unfold finishCached finishBuild
  have same (f : List Module → Built → Bool → Err Unit) (e : f = @Reread.everything) :
      finishBy f e = finishBy (@Reread.everything) rfl := by cases e; rfl
  exact same _ _

#print axioms finishCached_eq

def Candidate.finish {ms : List Module} (c : Candidate ms) (b : Built) (h : c.result = .ok b) :
    Err {out // Approved build ms out} :=
  finishBuild build ms b (c.correct.trans h)

theorem finish_eq {ms : List Module} (c : Candidate ms) (b : Built) (h : c.result = .ok b) :
    c.finish b h = certify build ms := by
  have made := c.correct.trans h
  unfold certify
  split
  · rename_i e; rw [made] at e; contradiction
  · rename_i raw e
    cases Except.ok.inj (e.symm.trans made)
    rfl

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
