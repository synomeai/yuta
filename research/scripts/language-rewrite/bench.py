from common import *
from statistics import median
def source(n,k):
    x='S('*n+'a'+')'*n
    return 'Spec Nat { data N { Z; S(N); } } Proof Q : Nat { law go(a:N,b:N,e:b == b): '+x+' == '+x+' { '+'rewrite e; '*k+'refl } }'
def measure(n,k):
    p=work/'bench.yuta';p.write_text(source(n,k))
    xs={'RP':[],'IR':[]}
    for i in range(3):
        for m in (['RP','IR'] if i%2==0 else ['IR','RP']):
            rc,msg,t=cli(m,p,timeout=18)
            if rc or msg.count('this rewrite leaves')!=k:
                print('error',n,k,m,rc,t,msg[:160],flush=True);return
            xs[m].append(t)
    a,b=map(median,xs.values())
    print(n,k,a,b,round(b/a,2),xs,flush=True)
if __name__=='__main__':
    for n in [16,64,256]:
        for k in [0,8,32,128]:measure(n,k)
