"""Check skewed constructors, stopping at the first crash or limit."""
from diff import pair,w
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
p=w/'deep.yuta'
for n in [384,768,1536,3072,6144,12288]:
    p.write_text('Library L { data T { Z; P(T,T); } fn f(x:T):T { '+'P('*n+'x'+',Z)'*n+' } }\n')
    try:
        code,out=pair(f'deep{n}',[str(p)])
    except RuntimeError:
        break
    if code: break
