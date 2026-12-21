import K93.Link
namespace Yuta.K93.Examples
open K92 K92.Examples

def boolF : Family := ⟨.transparent,flag⟩
def idF : Family := ⟨.transparent,equality⟩
def shared : Package := {families := [boolF,idF]}
def bPin : Pin := ⟨⟨10,0⟩,boolF⟩
def ePin : Pin := ⟨⟨10,1⟩,idF⟩
def noise : Package := {families := [⟨.transparent,number⟩]}
def nPin : Pin := ⟨⟨11,0⟩,⟨.transparent,number⟩⟩
def boolAt (i : Nat) := T.fam i [] []
def arrow (a : T) := T.pi .many .linear a a
def direct (i : Nat) := T.lam .many .linear (boolAt i) (.v 0)
def invert (i : Nat) := T.lam .many .linear (boolAt i)
  (.elim i false (.v 0) (boolAt i) [.mk i 1 [] [],.mk i 0 [] []])
def codec (i : Nat) : Export :=
  ⟨arrow (boolAt i),.lam .many .linear (boolAt i)
    (.app (invert i) (.app (invert i) (.v 0)))⟩
def writer : Package := {imports := [bPin],exports := [
  ⟨arrow B,direct 0⟩,⟨arrow B,invert 0⟩,codec 0]}
-- Same imported type at a different local number.
def reader : Package := {imports := [nPin,bPin],exports := [
  ⟨arrow (boolAt 1),direct 1⟩,⟨arrow (boolAt 1),invert 1⟩]}
def base : Assembly := [(10,shared),(11,noise),(12,writer),(13,reader)]
def shuffled : Assembly := [(11,noise),(10,shared),(13,reader),(12,writer)]
def roundTrip (x : T) := T.app (.v 0) (.app (.v 1) x)
def law (op : T) (v : Bool) := T.fam 1 [B,op] [bit v]
def evidence (v : Bool) := T.mk 1 0 [B,bit v] []
def client : Client := {
  imports := [bPin,ePin], ports := [⟨.reuse,arrow B⟩,⟨.reuse,arrow B⟩],
  body := roundTrip (bit true), result := B,
  laws := [false,true].map fun v => law (roundTrip (bit v)) v }
def proofs := [evidence false,evidence true]
def formatClient : Client := {client with laws := client.laws ++
  [law (.app (.v 1) (bit true)) true]}
def original : List Key := [⟨12,0⟩,⟨13,0⟩]
def changed : List Key := [⟨12,1⟩,⟨13,1⟩]

-- Two instances of the exact same source. Constructors stay private.
def handle : Family := ⟨.opaqueType,flag⟩
def tokens : Package := {
  families := [handle],
  exports := [⟨B,bit true⟩,⟨arrow B,direct 0⟩] }
def pin (o : Nat) : Pin := ⟨⟨o,0⟩,surface handle⟩
def user (o : Nat) : Client := {
  imports := [pin o],ports := [⟨.linear,B⟩,⟨.reuse,arrow B⟩],
  body := .app (.v 0) (.v 1), result := B }
def relay : Package := {imports := [pin 22],exports := [⟨arrow B,direct 0⟩]}
def instances : Assembly := [(22,tokens),(23,tokens),(24,relay)]
end Yuta.K93.Examples

namespace Yuta.K93.Examples
open K92 K92.Examples
-- A new provider can supply both directions without owning the public types.
def upgrade : Assembly := [(31,{imports := [bPin],exports :=
  [⟨arrow B,invert 0⟩,⟨arrow B,invert 0⟩,codec 0]})]
def old : Selection := ⟨original,proofs⟩
def replacement : Selection := ⟨[⟨31,0⟩,⟨31,1⟩],proofs⟩

-- Slots: new writer, new reader, data adapter. The old persisted format
-- is fixed as the public Boolean itself. Check both possible old values.
def oldValue (v : Bool) := T.app (.v 1) (.app (.v 0) (bit v))
def durable : Client := {
  imports := [bPin,ePin],ports := client.ports ++ [⟨.reuse,arrow B⟩],
  result := B,body := oldValue true,
  laws := ([false,true].map fun v => law (.app (.v 1) (.app (.v 2) (bit v))) v) ++
    ([false,true].map fun v => law (oldValue v) v) }
def installed : Selection := ⟨original ++ [⟨12,0⟩],proofs ++ proofs⟩
def keepBytes : Selection := ⟨replacement.binding ++ [⟨12,0⟩],proofs ++ proofs⟩
def migrate : Selection := ⟨replacement.binding ++ [⟨12,1⟩],proofs ++ proofs⟩
end Yuta.K93.Examples
