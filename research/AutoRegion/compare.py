"""Compare five placement strategies against the same checked Machine samples."""
import sys
from itertools import product
from cases import cases,flow,bits
from run import Compiler,DPS,Scoped,Pooled,extract,check,Unsupported

sanitize = "--sanitize" in sys.argv
total = 0
totals = [[0]*5 for _ in range(5)]
sizes = [0]*5
different = [0]*5
extra = [(flow.with_name("Destination.yuta"),"Destination."+k,[bits]*arity)
         for k,arity in [("inspect",1),("both",2),("caller",2)]]
for path,key,domains in cases+extra:
    rows = list(product(*domains))
    width,table,samples = extract(path,key,rows)
    # Use the raw driver independently. A missing contract must be harmless.
    w,raw,_ = extract(path,key,[],raw=True)
    assert w==width and all(not x or x[2] is None for x in raw)
    assert [x and x[:2] for x in table]==[x and x[:2] for x in raw]
    results = []
    for k,c in enumerate((Compiler(table),Compiler(table,tail=True),DPS(raw),Scoped(raw),Pooled(raw))):
        c.width = max(width,c.width)
        source = c.render()
        for fn in c.funcs.values():
            part = fn.render()
            if path!=extra[0][0]:
                sizes[k] += len(part.encode())
            if k:
                writes = [l for l in part.splitlines()[1:] if "dst" in l]
                assert len(writes)<=1 and all("build(out, dst," in l for l in writes),writes
        stats = check(c,source,samples,sanitize)
        results.append(stats)
        for row in stats:
            totals[k] = [a+b for a,b in zip(totals[k],row)]
    assert results[0]==results[1],key
    if path==extra[0][0]:
        if key=="Destination.caller":
            assert all(row[1]==0 for stats in results for row in stats)
        elif key=="Destination.inspect":
            assert results[0]==results[4] and results[0]!=results[3]
        else:
            assert all(a[3]+1==b[3] for a,b in zip(results[0],results[4]))
    else:
        assert results[0]==results[3]==results[4],key
    for k,stats in enumerate(results):
        different[k] += sum(a!=b for a,b in zip(results[0],stats))
    print(key,len(rows),[s[-1] for s in results],flush=True)
    total += len(rows)
print("samples",total,"totals",totals,"changed",different,"original suite function bytes",sizes)
try:
    DPS(extract(flow,"Flow.delayed",[],raw=True)[1])
except Unsupported:
    pass
else:
    raise AssertionError("escaping closure accepted")
