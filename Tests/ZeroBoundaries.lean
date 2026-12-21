import K10.Zero.Transport
import K10.Zero.Opaque
import Tests.Zero

namespace Yuta.K10.Z.Boundaries
open UseTree K1 Transport
def lin : Mode := .pass .linear
def gone : Mode := .pass .erased
def shared : Mode := .pass .reuse
def ghost : Mode := .pass .ghostReuse
def idx : Mode := .index
def roles := [idx,gone,lin,ghost,shared]
def unitTy : Term n := .univ 0
def fnTy : Term n := .pi .many lin unitTy unitTy
def idFn : Term n := .lam .many lin unitTy (.var 0)
def env1 (b : Mode) := Ctx.bind .nil b fnTy

-- 1. The identity on syntax is a typed substitution, even across a mode
-- change. An observed single use passes both outer budgets. Capture fails.
def closeOver (k : Calls) : Term 1 :=
  .lam k lin unitTy (.app (.var 1) (.var 0))

example : Conv.Maps (env1 shared) (env1 lin) Term.var := by
  intro i
  have hi : i = 0 := by omega
  subst i
  rw [sub_id]
  exact ⟨_,.var _,Conv.Path.refl.join⟩

def acceptsOpen (b : Mode) (t : Term 1) : Bool := Id.run do
  let g := env1 b
  let some (u,_) := scan g t | return false
  return contracts t && (inferWith norm g t).isSome && accepts b (demand u 0)

#guard acceptsOpen shared (closeOver .many)
#guard !acceptsOpen lin (sub Term.var (closeOver .many))
#guard acceptsOpen lin (sub Term.var (closeOver .once))
#guard (inferWith norm (env1 lin) (closeOver .many)).isSome
#guard (scan (env1 lin) (closeOver .many)).isNone
#guard (scan (env1 shared) (closeOver .many)).any fun z =>
  accepts lin (act eye (demand z.1) 0)
#guard !verify (modes (env1 shared)) (modes (env1 lin)) eye
#guard verify (modes (env1 lin)) (modes (env1 lin)) eye

-- 2. Inner vs outer beta in a discarded argument. Both routes must be
-- checked, including the intermediate term, before comparing their codes.
def make : Term n := .lam .many shared unitTy (.lam .many shared unitTy (.var 1))
def discard : Term n :=
  .lam .many ghost (.pi .many shared unitTy unitTy) idFn
def before : Term 0 := .lam .many ghost unitTy
  (.app discard (.app make (.var 0)))
def inner : Term 0 := .lam .many ghost unitTy
  (.app discard (.lam .many shared unitTy (.var 1)))
def outer : Term 0 := .lam .many ghost unitTy idFn

example : Conv.Path before inner := .lam .refl (.app .refl .beta)
example : Conv.Path inner outer := .lam .refl .beta
example : Conv.Path before outer := .lam .refl .beta

def identityRun (t : Term 0) : Bool := Id.run do
  let some c := executable t | return false
  let some (.atom 36) := K7.run 64 [.atom 36] (.app c (.var 0)) | return false
  return true
#guard [before,inner,outer].all identityRun
#guard norm before == norm inner && norm inner == norm outer

-- K3e still matters. An erased lambda hides an application at source.
def exposed : Term 0 := .lam .once idx unitTy
  (.app (.lam .once lin fnTy (.var 0)) idFn)
#guard (executable exposed).any fun c => match c with | .app .. => true | _ => false
#guard identityRun exposed && identityRun (norm exposed)

-- 3. Alias one variable into two fields. Enumerate the modes of both
-- fields and the outer binder. Opening and closing uses the original roles.
def fields (b c : Mode) : Term n := .sigma b c fnTy fnTy
def duplicate (o b c : Mode) (reopen : Bool) : Term 0 :=
  let p : Term 1 := .pack (fields b c) (.var 0) (.var 0)
  .lam .once o fnTy (if reopen then
    .split p (fields b c) (.pack (fields b c) (.var 1) (.var 0)) else p)

def expected (o b c : Mode) : Bool :=
  match o with
  | .index => b == idx && c == idx
  | .pass .erased => (b == idx && c == gone) || (b == gone && c == idx)
  | .pass .linear => (b == idx && c == lin) || (b == lin && c == idx)
  | .pass .ghostReuse => [idx,gone,ghost].contains b && [idx,gone,ghost].contains c
  | .pass .reuse => true

def grid := roles.flatMap fun o => roles.flatMap fun b => roles.map fun c => (o,b,c)
#guard grid.length == 125
#guard grid.all fun (o,b,c) => [false,true].all fun reopen =>
  let t := duplicate o b c reopen
  (inferWith norm .nil t).isSome && (check t).isSome == expected o b c &&
    (check (norm t)).isSome == expected o b c

-- If a linear x is passed to a ghost field and also returned live, opening
-- the pair and ignoring the ghost may hide an invalid intermediate term.
def hiddenAlias : Term 0 := .lam .once lin fnTy
  (.split (.pack (fields ghost lin) (.var 0) (.var 0)) fnTy (.var 0))
#guard (inferWith norm .nil hiddenAlias).isSome && (check hiddenAlias).isNone
#guard (check (norm hiddenAlias)).isSome

-- 4. The same family signature has a formation-only and a value provider.
def familyTy : Term n := .pi .many lin (.univ 1) (.univ 1)
def onlyType : Term 0 := .lam .many lin (.univ 1) (.univ 0)
def valueFamily : Term 0 := .lam .many lin (.univ 1) (.var 0)
def byType : Term 1 := .lam .once lin (.app (.var 0) (.univ 0)) (.var 0)
def reveal : Term 1 := .var 0
def client (role : Mode) (t : Term 1) : Term 0 := .lam .once role familyTy t
def link (role : Mode) (t : Term 1) (f : Term 0) := Term.app (client role t) f
#guard [onlyType,valueFamily].all fun t =>
  inferWith norm .nil t == some familyTy && contracts t && family (familyTy (n := 0))
#guard (check onlyType).isNone && (check valueFamily).isSome
#guard [onlyType,valueFamily].all fun f =>
  identityRun (link idx byType f) && identityRun (norm (link idx byType f))
#guard (check (client idx reveal)).isNone && (check (client shared reveal)).isSome
#guard (check (link shared reveal onlyType)).isNone
#guard (check (link shared reveal valueFamily)).isSome

-- 5. Successful usage checking does not imply that a type has a runtime
-- representation. Test emission separately on all retained examples.
def noCode : Term 0 := .app (.lam .once shared (.univ 1) idFn) (.univ 0)
#guard (check noCode).isSome && (executable noCode).isNone && identityRun (norm noCode)
def planned (t : Term 0) : Bool :=
  match check t with
  | none => false
  | some (_,q) => Projection.ready q == (executable t).isSome
#guard (Tests.mixedDefs.map Prod.snd ++ [before,inner,outer,exposed,noCode]).all planned

#guard Opaque.certify .formation familyTy onlyType
#guard !Opaque.certify .value familyTy onlyType
#guard Opaque.certify .value familyTy valueFamily
#guard Opaque.accept .formation familyTy byType
#guard !Opaque.accept .formation familyTy reveal
#guard Opaque.accept .value familyTy reveal
-- A type-only provider and a value provider may produce distinct result
-- types. Type equivalence is a separate obligation even for identical code.
def byOtherType : Term 1 := .lam .once lin (.app (.var 0) fnTy) (.var 0)
def changedResult : Bool := Id.run do
  let left := link idx byOtherType onlyType
  let right := link idx byOtherType valueFamily
  let some (a,_) := check left | return false
  let some (b,_) := check right | return false
  return norm a != norm b && identityRun left && identityRun right
#guard changedResult

-- The input itself is a checked closed identity. Apply any returned
-- closure to a marker rather than comparing saved environments.
def observes (b : Mode) (x : Option K7.Value) : Bool :=
  match live b,x with
  | false,none => true
  | true,some f =>
    match K7.run 32 [f,.atom 91] (.app (.var 0) (.var 1)) with
    | some (.atom 91) => true
    | _ => false
  | _,_ => false

def observed (b c : Mode) (t : Term 0) : Bool := Id.run do
  let some code := executable t | return false
  let some (.pair x y) := K7.run 64 [] code | return false
  return observes b x && observes c y

def admitted := grid.filter fun (o,b,c) => expected o b c
#guard admitted.length == 39
#guard admitted.all fun (o,b,c) => [false,true].all fun reopen =>
  let t := Term.app (duplicate o b c reopen) idFn
  observed b c t && observed b c (norm t)
end Yuta.K10.Z.Boundaries
