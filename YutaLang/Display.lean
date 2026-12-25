import YutaLang.Source
import YutaRun.Layout

/-! Constructor expressions printed from VM values. -/
namespace YutaLang.Rows
open YutaRun (Value)
open YutaRun.Direct.Elim (unpack)

def display : Nat → Key → Value → E String
  | 0,_,_ => throw "output depth exhausted"
  | n+1,k,v => do
    let (j,xs) ← unpack k.root.decl v
    let some name := k.root.ctors[j.val]? | throw "unknown tag"
    if xs.isEmpty then return name
    let args ← ((← k.fields j).zip xs).mapM fun (t,x) => display n t x
    return name ++ "(" ++ String.intercalate ", " args ++ ")"

end YutaLang.Rows
