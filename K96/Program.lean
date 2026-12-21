import K95

namespace Yuta.K96
open K92 K92.Examples K93 K93.Examples

-- Two keys. Cell tags 0,1,2 mean missing,false,true. Replies add
-- 3 (committed) and 4 (refused before commit).
def enumeration (n : Nat) : Family := ⟨.transparent,{ctors := List.replicate n {}}⟩
def cellF := enumeration 3
def cmdF : Family := ⟨.transparent,{ctors := [
  {fields := [(.reuse,B)]},
  {fields := [(.reuse,B),(.reuse,B),(.reuse,B)]}]}⟩
def permitF : Family := ⟨.opaqueType,{ctors := [{}]}⟩
def api : Package := {families := [boolF,idF,cellF,cmdF,enumeration 5,permitF]}
def pins := api.families.mapIdx fun j x => Pin.mk ⟨60,j⟩ (surface x)
def boolPin := Pin.mk ⟨60,0⟩ boolF
def cellPin := Pin.mk ⟨60,2⟩ cellF

def cell := T.fam 2 [] []
def cmd := T.fam 3 [] []
def answer := T.fam 4 [] []
def permit := T.fam 5 [] []
def page := T.sigma .reuse .reuse cell cell
def state := T.sigma .linear .linear permit page
def result := T.sigma .linear .linear answer state
def stepTy := T.pi .many .linear state (.pi .once .linear cmd result)

structure Layout where
  swap : Bool
  flip : Bool
  deriving BEq, DecidableEq, Repr

def layouts : List Layout := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
def indexPkg : Package := {
  imports := [boolPin],exports := [⟨arrow B,direct 0⟩,⟨arrow B,neg⟩,
    ⟨arrow B,.lam .many .linear B (.elim 0 false (.v 0) B [bit false,bit false])⟩] }
-- Deliberately different local numbers in the writer and reader.
def codecPkg (writer : Bool) : Package :=
  let i := if writer then 0 else 1
  let a := T.fam i [] []
  let flip := T.lam .many .linear a (.elim i false (.v 0) a
    [.mk i 0 [] [],.mk i 2 [] [],.mk i 1 [] []])
  {imports := if writer then [cellPin] else [boolPin,cellPin],
   exports := [⟨arrow a,direct i⟩,⟨arrow a,flip⟩]}
def packages : Assembly := [(60,api),(61,indexPkg),(62,codecPkg true),(63,codecPkg false)]
def keys (l : Layout) : List Key := [⟨61,l.swap.toNat⟩,⟨62,l.flip.toNat⟩,⟨63,l.flip.toNat⟩]
def ports : List Port := [⟨.reuse,arrow B⟩,⟨.reuse,arrow cell⟩,⟨.reuse,arrow cell⟩]

def data (j : Nat) := T.mk 2 j [] []
def reply (j : Nat) := T.mk 4 j [] []
def choose (ty b lo hi : T) := T.elim 0 false b ty [lo,hi]
def mkState (ticket left right : T) :=
  T.pack state ticket (.pack page left right)
def finish (out ticket left right : T) :=
  T.pack result out (mkState ticket left right)
def cellReply (x : T) := T.elim 2 false x answer [reply 0,reply 1,reply 2]

-- After opening state and page: right, left, page, ticket, command,
-- state, decode, encode, index. Command fields are added at the front.
def getBranch :=
  let raw := choose cell (.app (.v 9) (.v 0)) (.v 2) (.v 1)
  finish (cellReply (.app (.v 7) raw)) (.v 4) (.v 2) (.v 1)
def rejected := finish (reply 4) (.v 6) (.v 4) (.v 3)
def putBranch (failure : T) :=
  let encoded := T.app (.v 10) (choose cell (.v 1) (data 1) (data 2))
  let commit := choose result (.app (.v 11) (.v 2))
    (finish (reply 3) (.v 6) encoded (.v 3))
    (finish (reply 3) (.v 6) (.v 4) encoded)
  choose result (.v 0) failure commit

def stepTerm (failure := rejected) :=
  T.lam .many .linear state (.lam .once .linear cmd
    (.split (.v 1) result (.split (.v 0) result
      (.elim 3 false (.v 4) result [getBranch,putBranch failure]))))

-- Each law is a K92 Id goal instantiated by the chosen ports.
def laws (off : Nat) : List T :=
  let index := T.v (off+2)
  let cycle := fun x => T.app (.v off) (.app (.v (off+1)) x)
  ([false,true].map fun b => T.fam 1 [B,.app index (.app index (bit b))] [bit b]) ++
  ([0,1,2].map fun j => T.fam 1 [cell,cycle (data j)] [data j]) ++
  [.fam 1 [cell,.app (.v (off+1)) (data 0)] [data 0]]
def witnesses : List T := [evidence false,evidence true] ++
  [0,1,2,0].map fun j => T.mk 1 0 [cell,data j] []
def storeClient : Client := {
  imports := pins,ports := ports,body := stepTerm rejected,result := stepTy,laws := laws 0}
def selectLayout (l : Layout) : Selection := ⟨keys l,witnesses⟩

-- Old index, encoder, decoder, new index, encoder, decoder. Restore
-- both logical values before constructing the new physical pair.
def migration :=
  let move := fun b =>
    let raw := choose cell (.app (.v 10) (bit b)) (.v 1) (.v 0)
    T.app (.v 6) (.app (.v 8) raw)
  let a := move false
  let b := move true
  T.lam .many .linear state
    (.split (.v 0) state (.split (.v 0) state
      (choose state (.app (.v 7) (bit false))
        (mkState (.v 3) a b) (mkState (.v 3) b a))))
def migrationClient : Client := {
  imports := pins,ports := ports ++ ports,body := migration,
  result := arrow state,laws := laws 3 ++ laws 0}
def transition (a b : Layout) : Selection := ⟨keys a ++ keys b,witnesses ++ witnesses⟩

def compile (c : Client) (s : Selection) : Except K95.Preflight.Failure Val := do
  let (_,v) ← K95.Preflight.launch packages c s ⟨0,fun _ => none,[]⟩ (fun _ => some [])
  return v
end Yuta.K96
