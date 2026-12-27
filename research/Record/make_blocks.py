from pathlib import Path
def fields(p): return ', '.join(p+str(i) for i in reversed(range(8)))
def block(p,top,fn,start=0):
 for i in reversed(range(start,8)):top=f'{fn}({top}, {p}{i})'
 return top
def typ(p,con):return f'{con}({fields(p)})'
def combine(name,fn,law,ty,con,op):
 X=typ("x",con); Y=typ("y",con); Z=typ("z",con)
 s=f'''  fn {name}(a: N, x: {ty}): N {{
    match x {{ {X} =>
      {block('x','a',fn)}; }}
  }}
  law {name}Sum(x: {ty}, y: {ty}, c: Bit):
      (d: Bit, (z: {ty}, ({op}(x, y, c) == (d, z),
        (a: N) -> (b: N) -> total({name}(a, x), {name}(b, y), c) == {name}(total(a, b, d), z)))) {{
    match x {{ {X} => match y {{ {Y} =>
'''
 for i in range(8):
  s+=f'      let (d{i}, (z{i}, (e{i}, h{i}))) = {law}(x{i}, y{i}, '+('c' if i==0 else f'd{i-1}')+');\n'
 s+=f'      (d7, ({Z}, (\n        {{ '+''.join(f'rewrite e{i}; ' for i in range(8))+'refl },\n        fn(a) { fn(b) {\n'
 for i in range(8):
  s+=f'          rewrite h{i}('+block("x","a",fn,i+1)+', '+block("y","b",fn,i+1)+');\n'
 s+='          refl\n        } })))'+';\n    }; }\n  }\n'
 return s
p=Path('Columns.yuta')
s=p.read_text().split('  fn octet(')[0].rstrip()
if s.endswith('\n}'):s=s[:-1]
p.write_text(s.rstrip()+'\n'+combine('octet','push','bit','Byte','B','addByte')+combine('word','octet','octetSum','U64','U64','addU64')+'}\n')
def suc(i, expr):return 'S('*i+expr+')'*i
def lift(n,b):return ' '.join('rewrite grow('+str(i)+', '+b+');' for i in reversed(range(n)))+' rewrite base('+b+');'
def divstep(name,fn,law,ty,con,op):
 X=typ("x",con); Q=typ("q",con)
 s=f'''  law {name}Div(x: {ty}, r: Ten):
      (q: {ty}, (s: Ten, ({op}(r, x) == (q, s),
        (a: N) -> {name}(dec(a, r), x) == dec({name}(a, q), s)))) {{
    match x {{ {X} =>
'''
 for i in reversed(range(8)):
  s+=f'      let (q{i}, (s{i}, (e{i}, h{i}))) = {law}(x{i}, '+('r' if i==7 else f's{i+1}')+');\n'
 s+=f'      ({Q}, (s0, (\n        {{ '+''.join(f'rewrite e{i}; ' for i in reversed(range(8)))+'refl },\n        fn(a) {\n'
 for i in reversed(range(8)):
  s+=f'          rewrite h{i}('+block("q","a",fn,i+1)+');\n'
 return s+'          refl\n        })));\n    }\n  }\n'
s='''  // dec(a,r) is 10*a + r, without any machine overflow.
  fn number(d: Ten): N {
    match d { '''+''.join(f'{i} => {i}; ' for i in range(10))+''' }
  }
  fn dec(a: N, r: Ten): N {
    match a { 0 => number(r); S(i) => '''+suc(10,'dec(i, r)')+'''; }
  }
  law growTen(a: N, b: Bit): push('''+suc(10,'a')+', b) == '+suc(20,'push(a, b)')+''' {
'''+''.join('    rewrite grow('+suc(i,'a')+', b);\n' for i in reversed(range(10)))+'''    refl
  }
  law propagate(a: N, r: Ten, x: Bit, q: Bit, s: Ten,
      e: push(number(r), x) == dec(val(q), s)):
      push(dec(a, r), x) == dec(push(a, q), s) {
    match a {
      0 => rewrite base(q); e;
      S(i) => rewrite growTen(dec(i, r), x); rewrite grow(i, q); rewrite propagate(i, r, x, q, s, e); refl;
    }
  }
  law low(d: Ten, b: Bit): push(number(d), b) == '''+suc(0,'total(plus(number(d), number(d)), 0, b)')+''' {
    match d {
'''+''.join(f'      {i} => {{ {lift(i,"b")} match b {{ 0 => refl; 1 => refl; }} }};\n' for i in range(10))+'''    }
  }
  law divTable(x: Bit, r: Ten):
      (q: Bit, (s: Ten, (tenBit(r, x) == (q, s), total(plus(number(r), number(r)), 0, x) == dec(val(q), s)))) {
    match r {
'''+''.join(f'      {i} => match x {{ 0 => ({i//5}, ({2*i%10}, (refl, refl))); 1 => ({i//5}, ({2*i%10+1}, (refl, refl))); }};\n' for i in range(10))+'''    }
  }
  law bitDiv(x: Bit, r: Ten):
      (q: Bit, (s: Ten, (tenBit(r, x) == (q, s), (a: N) -> push(dec(a, r), x) == dec(push(a, q), s)))) {
    let (q, (s, (e, h))) = divTable(x, r);
    (q, (s, (e, fn(a) { propagate(a, r, x, q, s, { rewrite low(r, x); h }) })))
  }
'''
s=s.replace('=> { rewrite','=> rewrite').replace('refl; } };','refl; };')
s+=divstep('octet','push','bitDiv','Byte','B','tenByte')+divstep('word','octet','octetDiv','U64','U64','ten').replace('(x: U64, r: Ten)','(x: U64)').replace('ten(r, x)','ten(x)').replace('word(dec(a, r)','word(dec(a, 0)').replace('octetDiv(x7, r)','octetDiv(x7, 0)')
p.write_text(p.read_text().rstrip()[:-1]+s+'}\n')
