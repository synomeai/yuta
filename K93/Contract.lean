import K93.Examples

/-! K9.3a,d,f. Real K92 terms. The client only knows Bool and Id.
    The existential representation and the provider's law are erased. -/
namespace Yuta.K93.Contract
open K92 K92.Examples K93.Examples

def pub := [flag,equality]
def eq (x y : T) := T.fam 1 [B,x] [y]
def restore (w r x : T) := T.app r (.app w x)
def writeTy := T.pi .many .linear B (.v 1) -- under A
def readTy := T.pi .many .linear (.v 1) B -- under A,w
def lawTy := T.pi .many .linear B (eq (restore (.v 2) (.v 1) (.v 0)) (.v 0))
def tailTy := T.sigma .reuse .ghostReuse readTy lawTy
def opsTy := T.sigma .reuse .linear writeTy tailTy
def spec := T.sigma .ghostReuse .linear (.u 0) opsTy

-- The upper guarantee mentions neither the representation nor the operations.
def output (b : Bool) := T.sigma .linear .erased B (eq (.v 0) (bit b))
-- After three splits the context starts with h, r, w, A (interleaved
-- with the two already consumed tails).
def unpack (goal body : T) :=
  T.split (.v 0) goal (.split (.v 0) goal (.split (.v 0) goal body))
def useBody (b : Bool) (proof : T) :=
  unpack (output b) (.pack (output b) (restore (.v 3) (.v 1) (bit b)) proof)
def useSpec (b : Bool) := useBody b (.app (.v 0) (bit b))
def consumer (b : Bool) := T.lam .once .linear spec (useSpec b)

-- Proof of the entire Bool law by dependent elimination, checked against
-- the selected operations when constructing the dependent pair.
def proveLaw (w r : T) := T.lam .many .linear B
  (.elim 0 false (.v 0) (eq (restore w r (.v 0)) (.v 0))
    [evidence false,evidence true])
def bundle (a w r h : T) :=
  T.pack spec a (.pack (plug pub [a] opsTy) w
    (.pack (plug pub [a,w] tailTy) r h))
def provide (a w r : T) := bundle a w r (proveLaw w r)
def plain := provide B (direct 0) (direct 0)
def reverse := provide B neg neg
def broken := provide B neg (direct 0)
def stale := bundle B neg (direct 0) (proveLaw (direct 0) (direct 0))

-- A second representation private to the provider.
def opt := T.fam 2 [B] []
def inject := T.lam .many .linear B (.mk 2 1 [B] [.v 0])
def project := T.lam .many .linear opt (.elim 2 false (.v 0) B [bit false,.v 0])
def boxed := provide opt inject project
def packageOf (t : T) (extras : List Family := []) : Package := {
  imports := [bPin,ePin], families := extras, exports := [⟨spec,t⟩] }
def providers : Assembly :=
  [(10,shared),(41,packageOf plain),(42,packageOf reverse),
    (43,packageOf boxed [⟨.localOnly,optionD⟩])]
def clientOf (b : Bool) : Client := {
  imports := [bPin,ePin], ports := [⟨.linear,spec⟩],
  body := useSpec b, result := output b }
def pick (o : Nat) : Selection := ⟨[⟨o,0⟩],[]⟩
end Yuta.K93.Contract
