import Yuta.Surface.Approval
import Yuta.Surface.Parse

/- A small builder for a law of congruence over one index. No change to
   kernel admission or to rereading. Only the original modules are certified. -/
namespace Limits4.Indexed
open Surface UK2 UK2.Expr

def make (key : String) (entry : FnEntry) : M Unit := do
  let (names,bs,out) ← signature key key entry
  let [_,_,eq,fn] := bs | throw (.said "expected two arguments, evidence and a function")
  let some (.rewrite _ false (.name _ h []) (.name _ "refl" [])) := entry.decl.body
    | throw (.said "expected a forward rewrite followed by refl")
  unless names[2]? == some h && names.eraseDups == names do throw (.said "ambiguous evidence")
  let .fam k [_,.var 1,.var 0] := eq.ty | throw (.said "expected indexed equality")
  let .pi call mode (.fam carrier [_]) result := fn.ty | throw (.said "expected function")
  let .fam dest [.app (.var 0) (.var 3),.app (.var 0) (.var 2)] := out
    | throw (.said "not congruence")
  if anyVar (fun _ => true) result then throw (.said "dependent result needs transport")
  let f ← family (← get).env k
  let [row] := f.rows | throw (.said "expected equality")
  -- Under i, x, y, evidence, bind the consumer at the new i.
  let consumer := Expr.pi call mode (.fam carrier [.var 3]) result
  let goal := Expr.fam dest [.app (.var 0) (.var 3),.app (.var 0) (.var 2)]
  let motive := f.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam k [.var 2,.var 1,.var 0]) (.pi .many fn.mode consumer goal))
  let bits := row.fields.map fun _ => false
  let b ← branchScope k row bits motive
  let .pi c m a (.fam q [left,right]) ← normal (b.goal k 0 row motive)
    | throw (.said "unexpected branch")
  unless left == right && q == dest do throw (.said "not reflexive")
  let arm := b.abstractBody (.lam c m a (.intro dest 0 [left]))
  let body := Expr.app (.elim k [bits] motive [arm] (.var 1)) (.var 0)
  discard <| finish key entry.decl names (pis false bs out) (lams bs body)

def prepare (all : List Surface.Module) : Err Built := do
  let w ← load all [] false
  let [(key,entry)] := w.fns | throw "one law only"
  unless entry.decl.law do throw "not a law"
  let (w,_) ← (checkAll w (· != key)).last
  let (_,w) ← (make key entry w).mapError Refusal.show
  return {world := w, owed := w.holes}

def test (source : String) : Err Unit := do
  let ms ← Surface.parse "case" source
  discard <| certify prepare ms

#eval show IO Unit from do
  let s ← IO.FS.readFile "research/scripts/world-allocator/cases/IndexedRewrite.yuta"
  for (tag,src,ok) in [("fixed",s,true),("shift",s.replace "R(Z)" "R(S(Z))",true),
      ("renamed",s.replace "Make" "Node",true),
      ("wrong result",s.replace "== f(w)" "== Z",false),
      ("wrong hypothesis",s.replace "v == w" "v == v",false)] do
    let r := test src
    match r with
    | .ok _ => IO.println s!"{tag}: approved"
    | .error e => IO.println s!"{tag}: {e}"
    unless r.isOk == ok do throw (IO.userError tag)
end Limits4.Indexed
