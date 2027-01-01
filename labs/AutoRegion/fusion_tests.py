"""Compare the same scoped DPS backend with and without certified reductions."""
from itertools import product
import sys
from cases import cases,flow,bits,lists
from run import Scoped,extract,check,Unsupported

# Each expected pair counts real allocations in emitted C, excluding input.
focused = [
    ("Destination","both",2,4,2), ("Destination","inspect",1,2,1),
    ("Destination","caller",2,[1,1,3,3],[1,1,3,3]),
    ("FusionCases","wide",3,2,1), ("FusionCases","shared",1,3,2),
    ("FusionCases","nested",1,2,0), ("FusionCases","linear",1,1,0),
    ("FusionCases","splitPair",3,1,1), ("FusionCases","exposed",3,3,1)]
targets = {mod+"."+fn:(a,b) for mod,fn,arity,a,b in focused}
extra = [(flow.with_name(mod+".yuta"),mod+"."+fn,[bits]*arity)
         for mod,fn,arity,a,b in focused]
unified = "--unified" in sys.argv
deforest = unified or "--deforest" in sys.argv
cross = deforest or "--cross" in sys.argv
if cross:
    targets = {k:(b,b) for k,(_,b) in targets.items()}
    targets.update({
        "Destination.caller":([1,1,3,3],[1,1,2,2]),
        "Flow.shared":(3,2), "Flow.siblings":([2,3],[1,2]),
        "Flow.local":(2,2), "Flow.pairCall":(2,2)})
    for name,arity,a,b in [
            ("direct",1,1,0),("wide",3,1,0),("empty",1,2,1),
            ("project",2,1,0),("sharing",1,2,2)]:
        key = "CrossCases."+name
        targets[key] = (a,b)
        extra.append((flow.with_name("CrossCases.yuta"),key,[bits]*arity))
if deforest:
    targets = {k:(b,b) for k,(_,b) in targets.items()}
    targets.update({"Flow.scratch":(2,1),"Flow.through":(2,1)})
    for name,a,b in [("deep",3,0),("pairs",2,0),("shared",2,2)]:
        key = "ChainCases."+name
        targets[key] = (a,b)
        extra.append((flow.with_name("ChainCases.yuta"),key,[bits]))
    inputs = lists("Next","End",bits,5)+["Next(Off, "*40+"End"+")"*40]
    for name in ["full","short","escapes"]:
        extra.append((flow.with_name("DeforestCases.yuta"),"DeforestCases."+name,[inputs]))
if unified:
    leaves = ["Leaf(Off)","Leaf(On)"]
    trees = leaves
    for _ in range(2):
        trees = leaves+[f"Fork({x},{y})" for x,y in product(trees,repeat=2)]
    trees.append("Fork(Leaf(On),"*15+"Leaf(Off)"+")"*15)
    tips = ["Tip","Mark(Off)","Mark(On)"]
    wide = tips+[f"Three({x},{y},{z})" for x,y,z in product(tips,repeat=3)]
    wide.append("Three(Tip,Mark(On),"*12+"Mark(Off)"+")"*12)
    new = [("TreeCases",name,trees) for name in ("full","ordered","escapes")]
    new += [("ManyCases",name,wide) for name in ("full","unsafeShape")]
    extra = [(flow.with_name(mod+".yuta"),mod+"."+name,[xs]) for mod,name,xs in new]+extra
count = 0
totals = [0,0]
for path,key,domains in extra+cases:
    rows = list(product(*domains))
    width,raw,samples = extract(path,key,rows,raw=True,fused=cross,cross=deforest,deforest=unified)
    w,fused,_ = extract(path,key,[],fused=True,cross=cross,deforest=deforest,unified=unified)
    assert w==width and [x and x[0] for x in raw]==[x and x[0] for x in fused]
    results = []
    for i,table in enumerate([raw,fused]):
        compiler = Scoped(table)
        compiler.width = max(width,compiler.width)
        src = compiler.render()
        if unified and key in ("TreeCases.full","TreeCases.ordered","ManyCases.full"):
            family = "ManyCases.T#" if key.startswith("Many") else "TreeCases.Tree#"
            assert any(k.startswith(family) for k in compiler.families)==(i==0),key
        # Inspect constructed families before the test driver registers input types.
        if deforest and key in ("Flow.pipeline","DeforestCases.short","DeforestCases.full"):
            family = "Flow.Chain#" if key=="Flow.pipeline" else "DeforestCases.List#"
            assert any(k.startswith(family) for k in compiler.families)==(i==0 and not unified),key
        stats = check(compiler,src,samples,"--sanitize" in sys.argv)
        if key in targets:
            expected = targets[key][1 if unified else i]
            if isinstance(expected,int):
                expected = [expected]*len(rows)
            assert [row[0] for row in stats]==expected,(key,i,stats)
        if i and key=="Destination.both":
            assert not any(name.startswith("Destination.Box#") for name in compiler.families)
            assert "->field[" not in compiler.entry.render()
        if cross and i and key in ("Destination.caller","Flow.shared","Flow.siblings",
                                    "Flow.pairCall","Flow.local","CrossCases.direct",
                                    "CrossCases.wide","CrossCases.empty","CrossCases.project"):
            assert len(compiler.funcs)==1 and "->field[" not in compiler.entry.render(),key
        if cross and i and key in ("Flow.drainCall","CrossCases.sharing"):
            assert raw[-1]==fused[-1],key
        totals[i] += sum(row[0] for row in stats)
        results.append(stats)
    if deforest:
        old,new = results
        if unified:
            if key in ("TreeCases.full","TreeCases.ordered","ManyCases.full"):
                for (x,),a,b in zip(rows,old,new):
                    cells = sum(x.count(tag) for tag in ("Leaf","Fork","Three","Tip","Mark"))
                    assert a[0]-b[0]==cells,(key,x,a,b)
                print(key,"deep",old[-1],new[-1],flush=True)
            else:
                assert old==new,key
                if key.startswith(("TreeCases.","ManyCases.")):
                    assert raw[-1]==fused[-1],key
        if key in ("Flow.pipeline","DeforestCases.short","DeforestCases.full"):
            sizes = [row[0].count("Next(") for row in rows]
            assert compiler.entry.rec == (key=="DeforestCases.full")
            if key=="DeforestCases.full":
                assert all(a[0]-b[0]==(0 if unified else n+1) for n,a,b in zip(sizes,old,new))
            else:
                assert "->field[1]" not in compiler.entry.render()
                for n,b in zip(sizes,new):
                    assert b[0]==(3 if n and key=="Flow.pipeline" else 1) and b[3]==1
            print(key,"length 40",old[-1],new[-1],flush=True)
        if key in ("DeforestCases.escapes","ChainCases.shared"):
            assert raw[-1]==fused[-1] and old==new
    count += len(rows)
    print(key,len(rows),"allocations",*[sum(r[0] for r in s) for s in results],flush=True)
try:
    Scoped(extract(flow,"Flow.delayed",[],fused=True,cross=cross,deforest=deforest,unified=unified)[1])
except Unsupported:
    pass
else:
    raise AssertionError("escaping closure accepted")
print(count,"inputs, allocations",totals)
