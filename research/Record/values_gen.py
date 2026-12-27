from pathlib import Path
exec(Path('make_blocks.py').read_text().split('def combine(')[0])
p=Path('Values.yuta')
s=p.read_text().rstrip()[:-1]
for name,fn,ty,con,flip,H,J,K in [('octet','push','Byte','B','flipByte','strict','separate','complement'),('word','octet','U64','U64','flipU64','octetLt','octetEq','octetFlip')]:
 X=typ('x',con); Y=typ('y',con)
 def a(i):return block('x','a',fn,i+1)
 def b(i):return block('y','b',fn,i+1)
 def fb(i):
  r='b'
  for j in reversed(range(i+1,8)): r=f'{fn}({r}, {("flipBit" if name=="octet" else "flipByte")}(x{j}))'
  return r
 s+=f'''  law {name}Lt(a: N, b: N, x: {ty}, y: {ty}, h: lt(a, b) == 1):
      lt({name}(a, x), {name}(b, y)) == 1 {{
    match x {{ {X} => match y {{ {Y} =>
'''
 for i in reversed(range(8)):
  s+=f'      let h{i} = {H}({a(i)}, {b(i)}, x{i}, y{i}, '+('h' if i==7 else f'h{i+1}')+');\n'
 s+='      h0;\n    }; }\n  }\n'
 s+=f'''  law {name}Eq(a: N, b: N, x: {ty}, y: {ty}, e: {name}(a, x) == {name}(b, y)):
      (a == b, x == y) {{
    match x {{ {X} => match y {{ {Y} =>
'''
 for i in range(8):
  s+=f'      let (u{i}, v{i}) = {J}({a(i)}, {b(i)}, x{i}, y{i}, '+('e' if i==0 else f'u{i-1}')+');\n'
 s+='      (u7, { '+''.join(f'rewrite v{i}; ' for i in range(8))+'refl });\n    }; }\n  }\n'
 s+=f'''  law {name}Flip(a: N, b: N, x: {ty}):
      total({name}(a, x), {name}(b, {flip}(x)), 1) == {name}(total(a, b, 1), 0) {{
    match x {{ {X} =>
'''
 for i in range(8): s+=f'      rewrite {K}({a(i)}, {fb(i)}, x{i});\n'
 s+='      refl;\n    }\n  }\n'
s+='''  law unique(x: U64, y: U64, e: mag(x) == mag(y)): x == y {
    let (u, v) = wordEq(0, 0, x, y, e); v
  }
  law zeroByte: octet(0, 0) == 0 {
    '''+'rewrite base(0); '*8+'''refl
  }
  law small(b: Byte): mag(U64(0, 0, 0, 0, 0, 0, 0, b)) == octet(0, b) {
    '''+'rewrite zeroByte; '*7+'''refl
  }
  law zero: mag(0) == 0 { rewrite small(0); zeroByte }
  law one: mag(1) == 1 { rewrite small(1); '''+'rewrite base(0); '*7+'''rewrite base(1); refl }
  law six: mag(6) == 6 { rewrite small(6); '''+'rewrite base(0); '*5+'''rewrite base(1);
    rewrite grow(0, 1); rewrite base(1); rewrite grow(2, 0); rewrite grow(1, 0); rewrite grow(0, 0); rewrite base(0); refl }
}
'''
p.write_text(s)
