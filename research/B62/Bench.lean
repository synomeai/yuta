import research.B62.Direct

open YutaLang B62.Stage YutaCore YutaUsage B62.Direct

namespace Bench

structure Env where
  n : Nat
  g : Ctx n
  names : List String

def add (a : Env) (name : String) (t : Expr) : E Env := do
  return ⟨_, .bind a.g Frame.lin (← lower [] a.names a.n t), name :: a.names⟩

def tensor (a b : Expr) := Expr.sig Frame.lin Frame.lin "_" a b

structure Flat where
  env : Env
  term : Term env.n
  ty : Term env.n

-- Negative control: specialize every request as a distinct bound operation.
-- Version numbers refer to states before a call. Replies are listed oldest first.
def flat (w : Wiring) : E Flat := do
  let n := w.sources.length
  let mut a : Env := ⟨_,.bind (.bind (.bind .nil .index (.univ 0))
    .index (.univ 0)) .index (.univ 0),["R","H","S"]⟩
  a ← add a "acc" (tensor (.ref "S") (.ref "H"))
  let op := Expr.bind false .once Frame.lin "_" (.ref "S") (tensor (.ref "S") (.ref "R"))
  for i in [:n] do a ← add a s!"f{i}" op
  let mk := fun (q : Expr × Expr) (i : Nat) =>
    let t := tensor (.ref "R") q.1
    (t,Expr.pack t (.ref s!"r{i}") q.2)
  let (_,h) := w.replies.foldl mk (.ref "H",.ref "h")
  let out := tensor (.ref "S") ((List.range n).foldl mk (.ref "H",.ref "h")).1
  let mut body := Expr.pack out (.ref s!"s{n}") h
  for (j,i) in w.sources.zipIdx.reverse do
    let call := Expr.app (.ref s!"f{i}") (.ref s!"s{j}")
    body := .split call "_" out s!"s{i+1}" s!"r{i}" body
  let t ← lower [] a.names a.n (.split (.ref "acc") "_" out "s0" "h" body)
  return ⟨a,t,← lower [] a.names a.n out⟩

@[noinline] def verifyFlat (p : Flat) : Bool :=
  (YutaCheck.check 2 p.env.g p.term p.ty).isOk

def accepts (w : Wiring) := match flat w with
  | .ok p => verifyFlat p
  | _ => false

def demand (x : E α) : IO α := IO.ofExcept x

-- Read the input inside each timed iteration. Prevent loop-invariant hoisting.
def time (name : String) (n reps : Nat) (a : α) (work : α → Bool) : IO Unit := do
  let ref ← IO.mkRef a
  unless work (← ref.get) do throw (IO.userError name)
  let mut times := []
  for _ in [:7] do
    let start ← IO.monoNanosNow
    for _ in [:reps] do
      unless work (← ref.get) do throw (IO.userError name)
    let ns := ((← IO.monoNanosNow) - start)/reps
    times := ns::times
  let sorted := times.mergeSort
  IO.println s!"{name},{n},{reps},{sorted[0]!},{sorted[3]!},{sorted[6]!}"
  (← IO.getStdout).flush

def vectors (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (vectors n k).flatMap fun xs => (List.range n).map (·::xs)

def compare : IO Unit := do
  let mut count := 0
  let mut ok := 0
  for n in [0,1,2,3] do
    for xs in vectors (n+1) n do
      for ys in vectors (n+1) n do
        let w : Wiring := ⟨xs,ys⟩
        let b := accepts w
        if b != valid w then throw (IO.userError s!"disagree {repr w}")
        count := count+1
        if b then ok := ok+1
  IO.eprintln s!"wiring agreement {count} accepted {ok}"

def bench (path : String) : IO Unit := do
  IO.println "case,length,repeats,min_ns,median_ns,max_ns"
  for n in [1,2,4,8,12,16,20,32] do
    let w := canonical n
    let q ← demand (flat w)
    time "infer" n (max 1 (40/n/n)) q fun p => (YutaCheck.infer 2 p.env.g p.term).isOk
    time "scan" n (max 1 (40/n/n)) q fun p => (YutaCheck.scan 2 p.env.g p.term).isOk
    time "flat-check" n (max 1 (40/n/n)) q verifyFlat
    time "flat-build-check" n (max 1 (40/n/n)) w accepts
    time "direct-chain" n 1000 w valid
  time "ordinary-frame" 1 100 Frame.term (fun t => (Frame.compile t).isOk)
  time "direct-frame" 1 10000 (canonical 1) (fun w => (primitive w).isOk)
  let f ← demand (Rows.parseRows (← IO.FS.readFile path))
  let (batch,normal) := f.signatures.partition (B62.Stage.lifted f)
  let fs := batch.map (·.fn)
  let base := {f with signatures := normal, definitions := f.definitions.filter fun d => !fs.contains d.fn}
  time "project-step" 1 1 base fun src => (Rows.compileProject 256 src).isOk
  time "project-ordinary" 1 1 (f,Frame.term) fun (src,t) =>
    (B62.Stage.compileWith src (fun _ => Frame.compile t)).isOk
  time "project-direct" 1 1 (f,canonical 1) fun (src,w) =>
    (B62.Stage.compileWith src (fun _ => primitive w)).isOk
  let (_,ds) ← demand (B62.Stage.compile f)
  let some d := ds.find? (·.name == "run") | throw (IO.userError "missing run")
  let (_,alts) ← demand (B62.Stage.compileWith f (fun _ => primitive (canonical 1)))
  let some alt := alts.find? (·.name == "run") | throw (IO.userError "missing alternative")
  for n in [2,8,64,512,4096] do
    let x := "Batch(Empty0" ++ String.join (List.replicate (n/2) ",Push(A),Pop") ++ ")"
    let (s,cs) ← demand (input d x)
    time "parse-input" n (max 1 (128/n)) x fun arg => (input d arg).isOk
    time "run" n (max 1 (128/n)) cs fun cmds => (B62.Stage.run d s cmds 65536).isOk
    time "batch-total" n (max 1 (128/n)) x fun arg => (invoke d arg).isOk
    time "direct-run" n (max 1 (128/n)) cs fun cmds => (B62.Direct.execute alt s cmds 65536).isOk
    time "direct-total" n (max 1 (128/n)) x fun arg => (invokeDirect alt arg).isOk
def profile : IO Unit := do
  for n in [8,12,16,20] do
    let q ← demand (flat (canonical n))
    time "context" n 1 q fun t => (YutaCheck.context 2 t.env.g).isOk
    time "formation" n 1 q fun t => (YutaCheck.formation 2 t.env.g t.ty).isOk
    time "validate" n 1 q fun t => (YutaCheck.validate 2 t.term).isOk
    let .ok p := YutaCheck.scan 2 q.env.g q.term | throw (IO.userError "scan")
    time "modes" n 1 q fun a => (List.finRange a.env.n).all fun i => modes a.env.g i != .pass .reuse
    time "demand" n 1 p.val fun a => (List.finRange q.env.n).all fun i => (a.demand i).get 0 != Q.many
    time "listBudget" n 1 p.val fun a => (List.finRange q.env.n).all fun i => decide (Fits (modes q.env.g i) (a.demand i))
    time "budget" n 1 p.val fun a => decide (Budget q.env.g a.demand)

-- Compare the same alternating requests. The input is materialized before
-- the execution-only timer, using the same typed constructor boundary.
def library : IO Unit := do
  let f ← demand (Rows.parseRows (← IO.FS.readFile "Examples/B62Lib/History.yuta"))
  let g ← demand (Rows.parseRows (← IO.FS.readFile "Examples/B62/Ring.yuta"))
  IO.println "case,length,repeats,min_ns,median_ns,max_ns"
  time "compile-library" 1 1 f fun source => (Rows.compileProject 256 source).isOk
  time "compile-batch" 1 1 g fun source => (B62.Stage.compile source).isOk
  let p ← demand (Rows.compileProject 256 f)
  let stage ← demand (Rows.lookup p.library "run")
  let (_,ds) ← demand (B62.Stage.compile g)
  let some d := ds.find? (·.name == "run") | throw (IO.userError "no driver")
  for n in [2,8,16,32,64,128] do
    let src := (List.range (n/2)).foldl (fun s _ => s!"Get(Put({s},A))") "E0"
    let arg := "Batch(Empty0" ++ String.join (List.replicate (n/2) ",Push(A),Pop") ++ ")"
    let tree ← demand (Rows.nodeP.run src)
    let packet ← demand (Rows.certify stage.dom 256 (← demand (B62.Stage.literal 256 stage.dom tree)))
    let (state,cs) ← demand (B62.Stage.input d arg)
    let reps := max 1 (64/n)
    let (result,_) ← demand (stage.call packet 65536)
    time "one-result-check" n (max 8 reps) result.val fun v =>
      (Rows.certify stage.cod 256 v).isOk
    time "library-run" n reps packet fun x => (stage.call x 65536).isOk
    time "batch-run" n reps cs fun cmds => (B62.Stage.run d state cmds 65536).isOk
    time "library-total" n reps src fun x => (Rows.invoke 256 65536 p "run" x).isOk
    time "batch-total" n reps arg fun x => (B62.Stage.invoke d x).isOk


open YutaLang.Rows YutaRun.Direct

-- Same growing value, same 255 budget at every prefix. No rendering or IO.
def growing (k : Key) (nilTag next : Tag k.root.decl) (n : Nat) (reuse : Bool) : E V := do
  if reuse then
    if h : k.root.envelope = none then
      let mut s : Seal k 255 ← enclose nilTag []
      let _ ← s.packet h
      for _ in [:n] do
        s ← enclose next [.child s]
        let _ ← s.packet h
      return s.val
    throw "expected plain log"
  let mut v := (← certify k 255 (node k.root.decl nilTag [])).val
  for _ in [:n] do
    v := (← certify k 255 (node k.root.decl next [v])).val
  return v

def verifyLocal (k : Key) : E Unit := do
  let nilTag ← tagOf k "Nil"
  let next ← tagOf k "Saved"
  let read ← tagOf k "Read"
  let some page := k.arg | throw "missing page"
  let s : Seal k 255 ← enclose nilTag []
  let other := {k with owner := k.owner ++ "_other"}
  let different := {k with root := {k.root with ctors := k.root.ctors.reverse}}
  let changed := {k with arg := some {page with name := "OtherPage"}}
  unless (s.move k).isOk && !(s.move other).isOk && !(s.move different).isOk &&
      !(s.move changed).isOk do throw "incorrect reuse"
  unless !(enclose next [.child s,.child s]).isOk &&
      !(enclose next [.param s.val] : E (Seal k 255)).isOk &&
      !(enclose read [.child s,.param .absent]).isOk &&
      !(certify k 255 (node k.root.decl next [.absent])).isOk do throw "bad field"
  -- The selector of a different nominal family can have identical bits.
  unless (certify other 255 s.val).isOk do throw "expected representation alias"
  for n in [0,1,2,8,32,127,253,254,255,256] do
    for reuse in [false,true] do
      unless (growing k nilTag next n reuse).isOk == (n < 255) do throw "depth mismatch"

def localBench : IO Unit := do
  let f ← demand (Rows.parseRows (← IO.FS.readFile "Examples/B62Lib/History.yuta"))
  let p ← demand (Rows.compileProject 256 f)
  let a := (← demand (Rows.lookup p.library "run")).cod
  let [_,k] ← demand (a.fields (← demand (tagOf a "End"))) | throw (IO.userError "layout")
  demand (verifyLocal k)
  let nilTag ← demand (tagOf k "Nil")
  let next ← demand (tagOf k "Saved")
  IO.println "case,length,repeats,min_ns,median_ns,max_ns"
  for n in [8,16,32,64,128,254] do
    for reuse in [false,true] do
      time (if reuse then "local" else "full") n (max 2 (1024/n)) n fun len =>
        (growing k nilTag next len reuse).isOk

end Bench

def main (args : List String) : IO Unit := do
  if args == ["compare"] then Bench.compare
  else if args == ["profile"] then Bench.profile
  else if args == ["library"] then Bench.library
  else if args == ["local"] then Bench.localBench
  else Bench.bench "Examples/B62/Ring.yuta"
