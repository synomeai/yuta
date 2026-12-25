import research.HoleSearch

namespace HoleSearch.Cases
open YutaCore YutaUsage YutaCheck

def lin := Mode.pass .linear
def era := Mode.pass .erased
def allModes := [Mode.index,lin,era,.pass .reuse,.pass .ghostReuse]
def ctx (a b : Mode) := Ctx.bind (.bind .nil a (.univ 0)) b (.univ 0)
def pool : List (Term 2) := [.var 0,.var 1]

def trial (a b x y : Mode) :=
  let entries := table 1 (ctx a b) pool
  pairs 1 x y (.univ 0) (.univ 0) entries entries

def result {g : Ctx n} {a : Term n} (s : Search Issue (Solved g a)) :=
  (answers s).map fun v => (v.term,v.plan)

-- Oracle: substitute everything first, no cache and no early pruning.
def baseline (a b x y : Mode) :=
  let sig : Term 2 := .sigma x y (.univ 0) (.univ 0)
  pool.flatMap fun l => pool.filterMap fun r =>
    let t := Term.pack sig l r
    (check 1 (ctx a b) t sig).toOption.map (t,·)

def compareAll := allModes.all fun a => allModes.all fun b =>
  allModes.all fun x => allModes.all fun y =>
    decide (result (trial a b x y) = baseline a b x y)
#guard compareAll

def errors (s : Search Issue α) :=
  s.leaves.filterMap fun | .error e => some e | _ => none

-- Checking the whole budget at each hole would reject both variables.
#guard pool.all fun v => (check 1 (ctx lin lin) v (.univ 0)).toOption.isNone
#guard (answers (trial lin lin lin lin)).length == 2
#guard errors (trial lin lin lin lin) == [.rejected .budget,.rejected .budget]

-- The first candidate is locally valid, but the sibling needs that exact
-- resource. Keeping only the first answer loses the only solution.
def conflict (xs : List (Term 2)) :=
  pairs 1 lin lin (.univ 0) (.univ 0) (table 1 (ctx lin lin) xs)
    (table 1 (ctx lin lin) [.var 0])
#guard (answers (conflict [.var 0])).isEmpty
#guard (answers (conflict pool)).map (·.plan) == [.pack lin lin (.var 1) (.var 0)]

-- Type candidate changes the second hole. Failed substitutions do not escape.
def piTy : Term 1 := .pi .once lin (.univ 0) (.univ 0)
def dependent :=
  let g := Ctx.bind .nil lin (.univ 0)
  pairs 1 .index lin (.univ 1) (.var 0)
    (table 1 g [piTy,.univ 0]) (table 1 g [.var 0])
#guard errors dependent == [.rejected .mismatch]
#guard (answers dependent).map (·.plan) == [.pack .index lin .missing (.var 0)]

-- The erased type witness contributes one logical use, while type dependency
-- alone contributes none. Its runtime slot is never read.
def witness (mode : Mode) :=
  let g := Ctx.bind (.bind .nil era (.univ 1)) lin (.var 0)
  pairs 1 mode lin (.univ 1) (.var 0) (table 1 g [.var 1]) (table 1 g [.var 0])
#guard (answers (witness era)).map (·.plan) == [.pack era lin (.var 1) (.var 0)]
#guard errors (witness .index) == [.rejected .budget]
#guard errors (witness lin) == [.rejected .budget]

-- One provider may fail by fuel. This must never become a negative cache entry.
def alias : Term 1 := .app (.lam .once .index (.univ 1) (.var 0)) (.univ 0)
def retry (fuel : Nat) :=
  let g := Ctx.bind .nil lin (.univ 0)
  pairs fuel .index lin (.univ 1) (.var 0) (table fuel g [alias]) (table fuel g [.var 0])
#guard errors (retry 0) == [.unknown]
#guard (answers (retry 1)).length == 1

-- Same candidate syntax, different contexts and permitted captures.
def captured : Term 1 := .lam .many .index (.univ 0) (.var 1)
def cap (b : Mode) :=
  let g := Ctx.bind .nil b (.univ 0)
  let ty := Term.pi .many .index (.univ 0) (.univ 0)
  pairs 1 lin .index ty (.univ 1) (table 1 g [captured]) (table 1 g [.univ 0])
#guard errors (cap lin) == [.rejected .capture]
#guard (answers (cap (.pass .reuse))).length == 1
#guard status (retry 0) == .pending
#guard status (retry 1) == .found
#guard status (conflict [.var 0]) == .exhausted

-- Equal de Bruijn numerals do not denote the same binder after extension.
def outer := Ctx.bind .nil lin (.univ 0)
def entry : Entry outer := ⟨.var 0,_,.var 0,trivial⟩
def lifted : Entry (.bind outer era (.univ 0)) :=
  entry.move (weaken outer era (.univ 0))
example : lifted.term = .var 1 := rfl

-- A single erased slot is not reusable merely because it generates no read.
def ghostDup :=
  let e := table 1 (Ctx.bind .nil era (.univ 0)) [.var 0]
  pairs 1 era era (.univ 0) (.univ 0) e e
#guard errors ghostDup == [.rejected .budget]

-- One unresolved alternative must not suppress a checked sibling.
def mixed :=
  pairs 0 .index lin (.univ 1) (.var 0)
    (table 0 outer [alias,.univ 0]) (table 0 outer [.var 0])
#guard errors mixed == [.unknown]
#guard status mixed == .found
-- A repeated hole reuses its assignment but incurs both use-site demands.
-- Treating it as two distinct holes would spuriously find two solutions.
def sharedHole :=
  pairBy 1 lin lin (.univ 0) (.univ 0) (table 1 (ctx lin lin) pool) pure
#guard errors sharedHole == [.rejected .budget,.rejected .budget]
#guard status sharedHole == .exhausted

def mixedUse :=
  pairBy 1 .index lin (.univ 0) (.univ 0) (table 1 outer [.var 0]) pure
#guard (answers mixedUse).map (·.plan) == [.pack .index lin .missing (.var 0)]
end HoleSearch.Cases
