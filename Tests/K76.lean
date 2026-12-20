import research.IS1
import research.K76Data
import research.K76Resource

namespace Research.K76.Tests
open K71 K72 K70.Rights Data.Branch
#guard (Yuta.K7.check 12 two bad).isNone
#guard (Yuta.K7.check 12 one ok).isSome
#guard (Yuta.K7.check 12 two refused).isSome

def w : World := ⟨sample,.loan,42⟩
example : K76.run (Indexed.handler spec allowAll) (Indexed.encode (recover 3)) w =
    some ([(.close,3,some none)],⟨next sample,.owned,42⟩,.owned) := rfl
example : K76.run (Indexed.handler spec (deny .close)) (Indexed.encode (recover 3)) w =
    some ([(.close,3,none)],w,.loan) := rfl
example : wp (Indexed.handler spec (deny .close)) (Indexed.encode (recover 3)) w
    (fun r => r.2.2 = .loan) := by
  rw [wpExact,Indexed.agrees]
  exact ⟨_,rfl,by decide +revert⟩
example : ¬ wp (Indexed.handler spec (deny .close)) (Indexed.encode (recover 3)) w
    (fun r => r.2.2 = .owned) := by
  rw [wpExact,Indexed.agrees]
  rintro ⟨z,e,h⟩
  cases Option.some.inj e
  change Phase.loan = Phase.owned at h
  contradiction

example : Link.binary primary (K74.State.recovery 3) (emit (erase (K74.State.retryOK 3).1)) :=
  Link.product firstOK 3
example : Link.binary secondary (K74.State.recovery 3) (emit (erase (K74.State.retryOK 3).1)) :=
  Link.product secondOK 3
example : ¬ Link.binary secondary (K74.State.exactlyOnce 3) (emit (erase (K74.State.retryOK 3).1)) :=
  Link.noUpgrade secondOK sample

-- Two active keys at the same address cannot coexist, even on disjoint slots.
example (w : Shares.Current) (p : Shares.Part 2) (h : Shares.valid w p)
    (a : 0 < p sample 0) (b : 0 < p (next sample) 1) : False := by
  have e := ((h sample 0).2 a).symm.trans ((h (next sample) 1).2 b)
  have q := congrArg Key.epoch e
  change 0 = 1 at q
  contradiction
end Research.K76.Tests

namespace Research.K76.Tests
open K71 K75.Family
example : wp (ValueReply.handler spec) (ValueReply.encode (closeOnZero 3))
    ⟨sample,.loan,0⟩ (fun z => z.2.2 = .owned) := by
  rw [wpExact,ValueReply.agrees]
  exact ⟨_,rfl,(zeroCase sample).1⟩
example : wp (ValueReply.handler spec) (ValueReply.encode (closeOnZero 3))
    ⟨sample,.loan,1⟩ (fun z => z.2.2 = .loan) := by
  rw [wpExact,ValueReply.agrees]
  exact ⟨_,rfl,(zeroCase sample).2⟩
end Research.K76.Tests
