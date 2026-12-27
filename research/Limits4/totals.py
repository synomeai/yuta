"""Summarise the admission triples from corpus.py or sweep.py output."""
import sys,ast,re
from collections import Counter
def rows(lines):
    for line in lines:
        if ' Counter({' not in line: continue
        title,_,summary=line.strip().partition(' Counter(')
        if not summary.endswith(')'):continue
        triples=ast.literal_eval(summary[:-1])
        counts=Counter()
        for cs,n in triples.items():
            if not isinstance(cs,tuple) or len(cs)!=3 or not all(isinstance(x,int) for x in cs): continue
            a,m,l=cs
            counts['tests']+=n
            for name,rc in zip(('WB','MN','L4'),cs):
                if not rc:counts[name]+=n
                if rc not in (0,1,2): counts[name+'?']+=n
                if rc==0 and l in (1,2): counts[name+'only']+=n
                if rc in (1,2) and not l: counts['gain'+name]+=n
                if rc==0 and l not in (0,1,2): counts[name+'unresolved']+=n
        if counts: yield title,counts
if __name__=='__main__':
    import fileinput
    total=Counter()
    for k,c in rows(fileinput.input()):
        print(k,dict(c))
        total.update(c)
    print('total',dict(total))
