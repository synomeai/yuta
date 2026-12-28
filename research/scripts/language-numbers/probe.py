"""Extra inputs for the original Lean readers and both yuta parsers."""
from tests import *
from itertools import product
def lean(mod):
    return Path('Tests',mod+'.lean').read_text().split('def main (args')[0].split('def main : IO Unit := Tests.')[0].split('\n',1)[1]
lex=lean('OneLexer').split('/-- Short texts')[0]
lex+=lex[lex.index('def compare ('):].replace('def compare (','def raw (').replace('return same mine lean','''if same mine (lex file src) then return true
    if let .error e := mine then if let .error f := lex file src then throw (e ++ " vs " ++ f)
    return false''')
parser=lean('OneParser').split('/-- Programs with one token')[0]
rt=lean('RoundTrip').split('/-! Trees at random')[0]
probe=work/'Probe.lean'
probe.write_text('import Yuta.Surface.Link\nimport Yuta.Surface.Print\n'+lex+'\nend Tests.OneLexer\n'+parser+'\nend Tests.OneParser\n'+rt+'''
end Tests.RoundTrip
open Surface Tests
def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "mode path")
  let rows := (← IO.FS.readFile path).splitOn "\\n"
  let mut (diff,ok,printed) := (0,0,0)
  if mode == "lex" || mode == "raw" then
    let w ← OneLexer.load
    let names : OneLexer.Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
    let some cut := w.defs.lookup "Lexer.lex" | throw (IO.userError "lexer")
    for s in rows do
      try
        if ← (if mode == "raw" then OneLexer.raw else OneLexer.compare) w names cut "test" s then ok := ok+1
      catch e =>
        if diff < 6 then IO.println s!"{repr s} {e}"
        diff := diff+1
  else
    let w ← OneParser.load mode
    let names : OneParser.Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
    let some p := w.defs.lookup s!"{mode}.parse" <|> w.defs.lookup "Parser.parse" | throw (IO.userError "parser")
    for s in rows do
      if let .ok ms := parse "test" s then
        if let some e := RoundTrip.wrong ms then
          IO.println s!"print {e}"
          printed := printed+1
      try
        if ← OneParser.compare w names p "test" s then ok := ok+1
      catch e =>
        if diff < 8 then IO.println (e.toString.take 260)
        diff := diff+1
  IO.println s!"{mode} {rows.length} accepted {ok} diff {diff} print {printed}"
''')
def inputs():
    for m,d in product(['A','A@2','X2','Ab\'','Aあ'],['0','1','250','12345678901234567890']):
        n=m+'.'+d
        for part in ['fn f: B { # }','fn f: B { #(x) }','fn f: B { ?# }','fn f: B { let # = t; t }','fn f(#:B): B;','fn f(#) { # }','fn #: B;','data # { X; }','data B { #; }','data B { X = #; }','fn f: #;','fn f: V(#);','fn f: (#,B) -> #;','law l: # == #;','fn f: B { match b { # => x; 0 => y; } }','fn f: B { match b { #(x) => x; } }','fn f: B { let #(x) = b; x }','fn f: B { fn(#) { # } }','fn f[#]: B;','use #;','fn f: B { ? # }','fn f: B { #.0 }']:
            yield 'Library L { '+part.replace('#',n)+' }'
if __name__=='__main__':
    b=native(probe.relative_to(root),'Probe','yuta')
    alphabet="Aaz0_1'.@/ αあ"
    texts=['-o','A.0 -o','-on','-oA.2']+['A.'+''.join(xs) for xs in product(alphabet,repeat=3)]
    texts+=[''.join(xs) for xs in product("A.a0_'@1-/ ",repeat=3)]
    for mode,rows in [('lex',texts),('raw',texts),('Descent',list(inputs())),('Machine',list(inputs()))]:
        f=work/'inp'
        f.write_text('\n'.join(rows))
        print(run([b,mode,f]),flush=True)
