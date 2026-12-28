"""Reproduce the skewed-tree slowdown with a single definition."""
from diff import pair,w
p=w/'slow.yuta'
for n in [192,768,1536]:
    p.write_text('Library L { data T { Z; P(T,T); } fn f(x:T):T { '+'P('*n+'x'+',Z)'*n+' } }\n')
    for i in range(11):
        code,_=pair(f'slow{n}',[str(p)],i)
        assert code==0
