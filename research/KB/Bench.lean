import YutaLink.Component
open YutaCore YutaUsage ModuleBoundary
def two : Interface where
  n := 2
  ctx := .bind (.bind .nil (.pass .linear) (.univ 1)) (.pass .linear) (.univ 1)
  formed := .bind (.bind .nil ⟨2,_,.univ,_,.refl,.refl⟩) ⟨2,_,.univ,_,.refl,.refl⟩
  valid := .bind (.bind .nil trivial (by intro h; cases h)) trivial (by intro h; cases h)
def flipSub (v : Bool) : Sub two.n two.n := fun i => .var (if v then (if i.val == 0 then (1 : Fin 2) else (0 : Fin 2)) else i)
def getC (v : Bool) := certify 32 two two (flipSub v)
def test (n mode : Nat) : IO Unit := do
  let .ok swap := getC true | throw (IO.userError "bad")
  let .ok self := getC false | throw (IO.userError "bad")
  let mut total := 0
  let start ← IO.monoNanosNow
  for j in [:30] do
    let mut h := self
    let mut parity := false
    for k in [:n] do
      let v := (j+k)%3 != 0
      let g := if v then swap else self
      if mode == 0 then
        let .ok checked := certify 32 two two (fun i => sub h.term (g.term i)) | throw (IO.userError "recheck")
        h := checked
      else
        h := chain h g
        if mode == 2 then
          let x := h.term (0 : Fin 2)
          let y := h.term (1 : Fin 2)
          let p := h.plan (0 : Fin 2)
          let q := h.plan (1 : Fin 2)
          let pick : Sub two.n two.n := fun i => if i.val == 0 then x else y
          let plan : Plan.Images two.n two.n := fun i => if i.val == 0 then p else q
          have et : pick = h.term := by
            funext i
            change Fin 2 at i
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl|rfl <;> rfl
          have ep : plan = h.plan := by
            funext i
            change Fin 2 at i
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl|rfl <;> rfl
          h := ⟨pick,plan,et.symm ▸ h.typed, by rw [et]; exact h.valid, by rw [ep]; exact h.safe, by rw [et,ep]; exact h.supply⟩
      parity := xor parity v
      for i in List.finRange 2 do
        let e := if parity then swap else self
        unless h.term i == e.term i && h.plan i == e.plan i do throw (IO.userError "disagree")
        total := total+1
  let stop ← IO.monoNanosNow
  IO.println s!"{n} {mode} {total} {(stop-start)/1000} us"
#eval show IO Unit from do
  for r in [:5] do
    for n in [4,16,64,128] do
      for k in [:3] do test n ((k+r)%3)
