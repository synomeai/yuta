from diff import w,pair
def nest(f,x,n):
    return (f+'(')*n+x+')'*n
def comb(x,n,y='Z'):
    return 'P('*n+x+(','+y+')')*n
def check(label,t,reps=1,run=()):
    path=w/'stress.yuta'
    path.write_text('Library L { data T { Z; P(T,T); } '+t+' }\n')
    for i in range(reps):
        pair(label,['run',str(path),'--',*run] if run else [str(path)],i)

for n in [10,11,12,32,96,192]:
    check(f'comb{n}','fn f(x:T):T { '+comb('x',n)+' }',5)
for n in [8,10,11,12,13,14]:
    body='fn f0(x:T):T { x } '
    for i in range(n):
        body+=f'fn f{i+1}(x:T):T {{ P(f{i}(P(Z,x)),f{i}(P(P(Z,Z),x))) }} '
    check(f'growth{n}',body+f'law g: f{n}(Z) == f{n}(Z) {{ refl }}',3)
for n in [1,8,32,96]:
    body=''.join(f'fn f{i}(x:T):T {{ '+comb('x',20)+' } ' for i in range(n))
    check(f'decls{n}',body,3)
    check(f'late{n}',body+'fn changed(x:T):T { Z } law bad(x:T): f0(x) == changed(x) { refl }')
for n in [10,11,12,13]:
    pre='fn d(x:T):T { P(x,x) } fn e(x:T):T { P(x,x) } '
    for y in ['x','y','Z']:
        check(f'leaf{n}{y}',pre+'law g(x:T,y:T): '+nest('d','x',n)+' == '+nest('e',y,n)+' { refl }')
    check(f'run{n}',pre+'fn go(x:T):T { '+nest('d','x',n)+' }',run=['go','Z'])
    for y in ['a','b','c']:
        check(f'depth{n}{y}',pre+'fn at(f:T -> T,x:T):T { f(x) } law g(a:T,b:T): at(fn(c){ '+nest('d',y,n)+' },b) == '+nest('e','a',n)+' { refl }')
for n in [10,12,24]:
    for x in ['r','E','C(r,r)']:
        check(f'linear{n}{x}','type R { E; C(R,R); } fn f(r:R):R { '+'C('*n+x+',E)'*n+' }')
