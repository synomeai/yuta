import K7

namespace Research.K70.Borrow
open Yuta.K7 Yuta.Mixed

def pair (a b : Term n) := Term.sigma .linear .linear a (wk b)
def arrow (a b : Term n) := Term.pi .many .linear a (wk b)

-- Full, Read, lend : Full → Read ⊗ Read, recover : Read ⊗ Read → Full,
-- inspect : Read → Read, write : Full → Full, owner : Full.
def types := Ctx.bind (.bind .nil .ghostReuse (.univ 0)) .ghostReuse (.univ 0)
def lending := Ctx.bind types .reuse (arrow (.var 1) (pair (.var 0) (.var 0)))
def recovery := Ctx.bind lending .reuse (arrow (pair (.var 1) (.var 1)) (.var 2))
def api := Ctx.bind (.bind recovery .reuse (arrow (.var 2) (.var 2)))
  .reuse (arrow (.var 4) (.var 4))
def scope := Ctx.bind api .linear (.var 5)
def halves : Term 7 := .app (.var 4) (.var 0)
def reads : Term 9 := pair (.var 7) (.var 7)
def inspect (v : Term 9) : Term 9 := .app (.var 4) v
def finish (l r : Term 9) : Term 7 :=
  .app (.var 1) (.app (.var 3)
    (.split halves (wk (pair (.var 5) (.var 5))) (.pack reads l r)))
def good := finish (inspect (inspect (.var 1))) (inspect (.var 0))
def alias := finish (.var 0) (.var 0)
def writeDuring := finish (.app (.var 3) (.var 1)) (.var 0)

-- A closure holding a live reader can escape once if its result type permits it.
-- Keeping both readers for recovery AND capturing one must fail.
def later (k : Calls) : Term 9 := .lam k .linear (.var 7)
  (.pack (wk reads) (.var 2) (.var 0))
def callback (k : Calls) : Term 9 := .pi k .linear (.var 7) (wk reads)
def deferRead (k : Calls) : Term 7 :=
  .split halves (pair (.pi k .linear (.var 6) (wk (pair (.var 6) (.var 6)))) (.var 6))
    (.pack (pair (callback k) (.var 7)) (later k) (.var 0))
def returnedAndKept : Term 7 :=
  .split halves (pair (.var 7) (.pi .once .linear (.var 6) (wk (pair (.var 6) (.var 6)))))
    (.pack (pair (.var 8) (callback .once))
      (.app (.var 5) (.pack reads (.var 1) (.var 0))) (later .once))

-- Two issuances, four distinct linear variables. The public interface
-- must distinguish the origins if recovery requires matching halves.
def key : Term n := .pi .many .linear (.univ 0) (.univ 0)
def family := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse key (.univ 0))
def keys := Ctx.bind (.bind family .reuse key) .reuse key
def group (i : Fin 3) : Term 3 :=
  let h := Term.app (.var 2) (.var i)
  pair h h
def pools (distinct : Bool) :=
  Ctx.bind (.bind keys .linear (group 1)) .linear (wk (group (if distinct then 0 else 1)))
def cross (distinct mix : Bool) : Term 5 :=
  let aa := wk (wk (group 1))
  let bb := wk (wk (group (if distinct then 0 else 1)))
  let out := pair aa bb
  let up4 := fun a : Term 5 => wk (wk (wk (wk a)))
  .split (.var 1) (wk out)
    (.split (.var 2) (wk (wk (wk out)))
      (.pack (up4 out)
        (.pack (up4 aa) (.var 3) (if mix then .var 0 else .var 2))
        (.pack (up4 bb) (.var 1) (if mix then .var 2 else .var 0))))

-- Erased authority is still required at dereference. A copyable address
-- alone can escape; authorizing access from that address alone is unsafe.
def refs := Ctx.bind (.bind .nil .ghostReuse (.univ 0)) .reuse key
def token := Ctx.bind refs .erased (.var 1)
def readAPI := Ctx.bind token .reuse (.pi .many .erased (.var 2) (arrow key key))
def protectedRead : Term 4 := .app (.app (.var 0) (.var 1)) (.var 2)
def duplicateRead : Term 4 := .pack (pair key key) protectedRead protectedRead
def naked := Ctx.bind refs .reuse (arrow key key)
def unsafeReads : Term 3 :=
  .pack (pair key key) (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))

-- Even a well-typed factory may promise an arbitrary number of owners.
def issuer := Ctx.bind refs .reuse (arrow key (.var 1))
def minted : Term 3 :=
  let o := Term.app (.var 0) (.var 1)
  .pack (pair (.var 2) (.var 2)) o o

-- Left and right can have separate abstract types. Erasure removes the
-- slots, but the static distinction and the usage obligations remain.
def sides := Term.sigma (n := 2) .erased .erased (.var 1) (.var 1)
def receipts := Ctx.bind types .linear sides
def returnBoth (swap : Bool) : Term 3 :=
  .split (.var 0) (wk (wk sides))
    (.pack (wk (wk (wk sides))) (if swap then .var 0 else .var 1)
      (if swap then .var 1 else .var 0))

-- A region family R(lo,hi) and four abstract boundaries a,m,b,q.
def region := Ctx.bind .nil .ghostReuse
  (.pi .many .ghostReuse key (.pi .many .ghostReuse key (.univ 0)))
def bounds := Ctx.bind (.bind (.bind (.bind region .reuse key) .reuse key) .reuse key) .reuse key
def spanTy (a b : Fin 5) : Term 5 := .app (.app (.var 4) (.var a)) (.var b)
def fragments (adjacent : Bool) :=
  Ctx.bind (.bind bounds .linear (spanTy 3 2)) .linear (wk (spanTy (if adjacent then 2 else 0) 1))
def adjacentPair : Term 7 :=
  .pack (wk (wk (pair (spanTy 3 2) (spanTy 2 1)))) (.var 1) (.var 0)

end Research.K70.Borrow
