"""Check explicit encodings of the proposed motives, using the existing surface syntax."""
from run import *
nested=(D/'more/nested-index.yuta').read_text()
nested=nested.replace("  law keep", """  law aux(a:N,b:N,h:Q(add(a,b)),j:N,e:Even(j),u:j == add(a,b)):Q(add(a,b)) {
    match e { Zero => h; Two(n,i) => h; Any(x,y,i) => h; }
  }
  law keep""").replace('match e { Zero => h; Two(n, i) => h; Any(x, y, i) => h; }','aux(a,b,h,add(a,b),e,refl)')
as_eq=(D/'more/as-equation.yuta').read_text().split('  law passes')[0]+"""
  law aux(j:N,w:B(j)):N { match w as e { F(_) => 0; } }
  law ex(a:N,w:B(S(a)),c:N):N { match c { 0 => 0; S(_) => aux(S(a),w); } }
}"""
index="""Library M { data N { Z; S(N); } data W(x:N,y:N) { K(index k:N):W(k,k); }
fn f(index a:N,w:W(S(a),S(Z))):N { match w { K(k) => a; } } }"""
rec="""Library M { data N { Z; S(N); } type R { E; }
fn f(n:N,r:R):N { match n { Z => Z; S(k) => f(k,r); } } }"""
mut="""Library M { data N { Z; S(N); } type R { E; }
fn f(n:N,r:R):R { match n { Z => r; S(k) => g(k,r); } }
fn g(n:N,r:R):R { match n { Z => r; S(k) => f(k,r); } } }"""
def show(tag,s,args=()):
    for v in ['WB','MN','L4']:
        r=brief(invoke(v,['run','/dev/stdin','--',*args] if args else ['/dev/stdin'],6,512,s))
        print(tag,v,r[0],r[1][:165],flush=True)
if __name__=='__main__':
    for k,s in [('nested',nested),('as',as_eq),('index',index),('unused',rec),('mutual',mut)]:
        show(k,s)
    # The old specimen predates C5. Only remove the empty parameter list.
    show('fuel',(ROOT.parent/'MN/research/Equation/Fuel.yuta').read_text().replace('fn run()', 'fn run'),['run'])
    show('t2',(ROOT.parent/'LM/research/Limits2/t2-size.yuta').read_text())
