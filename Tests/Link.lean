import YutaLink.Link

namespace YutaLink.Tests
open YutaCore YutaUsage

def lin : Mode := .pass .linear
def reuse : Mode := .pass .reuse
def gone : Mode := .pass .erased

-- Two symbolic cells. The left cell may be overwritten, the right is linear.
def cells : Term n := .sigma reuse lin (.univ 1) (.univ 1)
def editTy : Term n := .pi .many lin cells cells
def update : Term n := .lam .many lin cells
  (.split (.var 0) cells (.pack cells (.univ 0) (.var 0)))
def wrapped : Term n := .lam .many lin cells (.app update (.var 0))
def rebuild : Term n := .lam .many lin cells
  (.app update (.split (.var 0) cells (.pack cells (.var 1) (.var 0))))
def unchanged : Term n := .lam .many lin cells (.var 0)

def predTy : Term n := .pi .many .index cells (.univ 0)
def desired : Term (n+2) := .app (.var 0) (.pack cells (.univ 0) (.var 1))

-- For all L,R,P, transport P(U0,R) to P(edit(L,R)).
def law (edit : Term n) : Term n :=
  .pi .once .index (.univ 1) (.pi .once .index (.univ 1)
    (.pi .once .index predTy (.pi .once lin desired
      (.app (.var 1) (.app (wk (wk (wk (wk edit)))) (.pack cells (.var 3) (.var 2)))))))

def witness : Term n :=
  .lam .once .index (.univ 1) (.lam .once .index (.univ 1)
    (.lam .once .index predTy (.lam .once lin desired (.var 0))))

def contract := Ctx.bind (.bind .nil reuse editTy) gone (law (.var 0))
def api : Term n := .sigma reuse gone editTy (law (.var 0))
def client := prepare 5 contract (.pack api (.var 1) (.var 0)) api

def impl (id : Nat) (t : Term 0) : Decl 2 :=
  ⟨⟨id,t⟩,ren Fin.elim0 t,fun _ => none⟩

def proofOf (id : Nat) (d : Decl 2) : Decl 2 :=
  ⟨⟨id,witness⟩,witness,fun i => if i = 1 then some d.stamp else none⟩

def direct := impl 10 update
def other := impl 11 wrapped
def noop := impl 12 unchanged

def registry : Registry 2
  | 10 => some direct
  | 11 => some other
  | 12 => some noop
  | 13 => some (impl 13 rebuild)
  | 20 => some (proofOf 20 direct)
  | 21 => some (proofOf 21 other)
  | 22 => some (proofOf 22 noop)
  | 23 => some { proofOf 23 direct with pins := fun _ => none }
  | 24 => some { proofOf 24 direct with pins := fun _ => some direct.stamp }
  | 25 => some { direct with stamp := ⟨25,wrapped⟩ }
  | 26 => some { direct with stamp := ⟨26,update⟩, source := .var 0 }
  | 27 => some { direct with stamp := ⟨27,update⟩, pins := fun i => if i = 0 then some ((proofOf 20 direct).stamp) else none }
  | 30 => some direct
  | 28 => some (proofOf 28 (impl 13 rebuild))
  | 29 => some (proofOf 29 (impl 25 wrapped))
  | _ => none

def choose (op ev : Nat) : Choice 2 := fun i => some (if i = 0 then ev else op)
def empty : Allocation := fun _ => none

def attempt (fuel : Nat) (c : Choice 2) : Result Unit := do
  let x ← client
  let p ← link fuel x registry c empty
  let q ← (YutaCheck.check 8 .nil p.entry p.expected).mapError Problem.checker
  if q = p.plan then return ()
  throw .image

def status (r : Result Unit) : Option Problem :=
  match r with
  | .ok _ => none
  | .error e => some e

#guard status (attempt 5 (choose 10 20)) == none
#guard status (attempt 5 (choose 11 21)) == none
#guard status (attempt 5 (choose 11 20)) == some .stale
#guard status (attempt 5 (choose 12 22)) == some (.checker (.rejected .mismatch))
#guard status (attempt 0 (choose 10 20)) == some (.checker .unknown)
#guard status (attempt 5 (choose 10 23)) == some .hidden
#guard status (attempt 5 (choose 10 24)) == some .order
#guard status (attempt 5 (choose 27 20)) == some .order
#guard status (attempt 5 (choose 26 20)) == some .hidden
#guard status (attempt 5 (fun _ => none)) == some (.missing 0)

#guard status (attempt 5 (choose 13 28)) == none
#guard status (attempt 5 (choose 25 29)) == some .image
#guard status (attempt 5 (choose 30 20)) == some .wrongRevision
#guard status (attempt 5 (choose 10 99)) == some (.missing 0)

-- Body and law are both checked. The operation type alone admits the no-op.
#guard (YutaCheck.check 5 .nil unchanged editTy).toOption.isSome
#guard (YutaCheck.convert 5 (n := 0) update wrapped).toOption.isSome
#guard (match YutaCheck.convert 5 (n := 0) update rebuild with
  | .error (.rejected .mismatch) => true
  | _ => false)

-- Two independent symbolic obligations using the same closed value.
def slots := Ctx.bind (.bind .nil lin (.univ 1)) lin (.univ 1)
def store : Registry 2 := fun i => some (impl i (.univ 0))
def aliases (a : Allocation) : Result Unit := do
  let sig := Term.sigma (n := 2) lin lin (.univ 1) (.univ 1)
  let x ← prepare 0 slots (.pack sig (.var 1) (.var 0)) sig
  let _ ← link 0 x store (choose 1 2) a
  return ()
#guard status (aliases (fun i => some ⟨0,i⟩)) == none
#guard status (aliases (fun i => some ⟨i,0⟩)) == none
#guard status (aliases (fun _ => some ⟨0,0⟩)) == some .collision

-- Honest references can be expanded from earlier reusable slots only.
def forward (b : Mode) : Result Unit := do
  let g := Ctx.bind (.bind .nil b (.univ 1)) lin (.univ 1)
  let sig := Term.sigma (n := 2) lin lin (.univ 1) (.univ 1)
  let x ← prepare 0 g (.pack sig (.var 1) (.var 0)) sig
  let first := impl 1 (.univ 0)
  let second : Decl 2 := ⟨⟨2,.univ 0⟩,.var 1,fun i => if i = 1 then some first.stamp else none⟩
  let _ ← link 0 x (fun i => some (if i = 1 then first else second)) (choose 1 2) empty
  return ()
#guard status (forward reuse) == none
#guard status (forward lin) == some .linearImport

end YutaLink.Tests
