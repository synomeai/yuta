import Yuta.Ownership.Ownership

open Research.Ownership

@[export probe_make] def makeCell (g v : Nat) : Cell := ⟨g, some v⟩
@[export probe_share] def shareCell (c : Cell) : Cell × Cell := (c, c)
@[export probe_read] def readCell (c : Cell) : Nat := c.value.getD 0
