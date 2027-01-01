"""Search before proof. Two abstract carriers, two labels, start unconstrained."""
from itertools import product
from collections import Counter
from pathlib import Path
from subprocess import check_output

B=range(2)
maps=list(product(B,repeat=2))
tables=list(product(B,repeat=4))
def at(t,x,y):
    return t[2*x+y]

def uniform(t,u):
    return any(all(at(t,x,y)==at(u,f[x],g[y]) for x,y in maps)
               for f,g in product(maps,repeat=2))

def fibres(t,u):
    return all(any(set(t[2*x:2*x+2]) <= set(u[2*y:2*y+2]) for y in B) for x in B)

def main():
    c=Counter()
    path=Path(__file__).resolve()
    answers=check_output(['lake','env','lean','--run',str(path.parents[2]/'Tests/ContextExchange_Scan.lean')],
                         cwd=path.parents[2],text=True).splitlines()
    assert len(answers)==len(tables)**2
    for answer,(t,u) in zip(answers,product(tables,repeat=2)):
        flat=set(t)<=set(u)
        dep=fibres(t,u)
        move=uniform(t,u)
        assert answer==str(int(move)),(t,u,answer,move)
        # All four cells can be matched with unrelated choices.
        point=all(any(at(t,x,y)==at(u,a,b) for a,b in maps) for x,y in maps)
        assert flat==point and (not move or dep) and (not dep or flat)
        brute=any(all(at(t,x,y)==at(u,f[x],gs[x][y]) for x,y in maps)
                  for f in maps for gs in product(maps,repeat=2))
        assert dep==brute
        c['pairs']+=1
        c['flat']+=flat
        c['dependent']+=dep
        c['uniform']+=move
        if flat and not dep: c['flat_gap']+=1
        if dep and not move: c['shared_gap']+=1
    xor=(0,1,1,0)
    either=(0,1,1,1)
    split=(0,0,1,1)
    assert not uniform(xor,either) and fibres(xor,either)
    assert not fibres(xor,split) and set(xor)==set(split)
    print(c)
    assert (c['flat'],c['dependent'],c['uniform'])==(226,202,114)
if __name__=='__main__':
    main()
