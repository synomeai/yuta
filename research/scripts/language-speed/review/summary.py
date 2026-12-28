"""python3 research/scripts/language-speed/review/summary.py .work/review/{ex,cases,stress,batch}"""
from collections import Counter,defaultdict
from statistics import median
import json,sys
groups=defaultdict(list)
counts=Counter()
totals=Counter()
for path in sys.argv[1:]:
    for line in open(path):
        label,args,same,m,s,_=json.loads(line)
        assert same
        cmd=args[0] if args[0] in ('run','exchange','fill','compare') else 'check'
        family='stress' if path.endswith('/stress') else 'batch' if path.endswith('/batch') else label
        counts[family,cmd,m[0]]+=1
        totals[cmd,m[0]]+=1
        groups[label].append((m,s))
print(sorted(counts.items()))
print(sorted(totals.items()),sum(totals.values()))
for key,rows in groups.items():
    if len(rows)<2: continue
    a,b=[median(r[k][1] for r in rows) for k in range(2)]
    print(key,len(rows),round(a,6),round(b,6),round(b/a,3),
          *[round(median(r[k][2] for r in rows)/2**20,2) for k in range(2)])
