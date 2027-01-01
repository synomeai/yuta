from itertools import product
from run import compile_file,Unsupported
from copy import deepcopy
import sys
import re

from cases import cases,flow

def reject_mutation(c, field, change):
    broken = deepcopy(c)
    change(broken.entry)
    try:
        broken.render()
    except Unsupported as error:
        if f"{field} disagrees with Lean" not in str(error):
            raise
    else:
        raise AssertionError(f"unexpected acceptance of corrupted {field}")
    print("rejected mismatched", field)

total = 0
for path,key,domains in cases:
    rows = list(product(*domains))
    c,stats,base = compile_file(path,key,rows,sanitize="--sanitize" in sys.argv)
    # No deferred dereference in a call argument, nested switch, return or
    # result initializer. Inspect function bodies only, not the I/O driver.
    for fn in c.funcs.values():
        for line in fn.render().splitlines():
            if "->field[" in line:
                assert re.fullmatch(r"Node \*const field\d+ = \w+->field\[\d+\];",line), line
    if key in ["Flow.siblings","Flow.drainCall"]:
        assert [i for _,_,i in c.entry.reuse] == [0]
        assert all(a[1]==1 and a[0]+1==b[0] for a,b in zip(stats,base))
    if key=="Flow.drainCall":
        _,callee,_ = c.entry.reuse[0]
        code = c.funcs[callee].render()
        assert re.search(rf"= f{callee}\([^,]+, NULL, NULL, field\d+\);",code)
    if key=="Flow.pairCall":
        assert all(a[1]==1 and a[0]+1==b[0] for a,b in zip(stats,base))
        _,callee,_ = c.entry.reuse[0]
        code = c.funcs[callee].render()
        assert code.index("a0->field[0]") < code.index("a0->field[1]") < code.index("switch")
        assert code.count("a0->") == 2
    total += len(rows)
    print(key,len(rows),"longest",stats[-1],"baseline",base[-1],flush=True)
    if key in ["Flow.local","Alias.fresh"]:
        assert all(a[1]==1 and a[0]+1==b[0] for a,b in zip(stats,base))
    if key in ["Flow.alias","Alias.observe","Payload.inspect","Flow.keep","Flow.pick"]:
        assert all(a[1]==0 for a in stats)
    if key in ["Flow.keepOnce","Flow.keepChild"]:
        assert not c.entry.reuse and not c.entry.early
        assert all(a[1]==0 for a in stats)
    if key=="Flow.second":
        assert [i for _,_,i in c.entry.reuse] == [1]
        assert all(a[1]==1 for a in stats)
    if key=="Flow.through":
        # copy keeps its input alive until test consumes the intermediate.
        box,copy,test = c.entry.sites
        assert c.entry.early == {box:test,copy:test}
        reject_mutation(c,"early",lambda f: f.early.update({box:copy}))
    if key=="Flow.choose":
        reject_mutation(c,"keep",lambda f: f.keep.remove(2))
        reject_mutation(c,"modes",lambda f: f.modes.__setitem__(1,"once"))
        assert c.entry.keep == [1,2]  # selector can be released before traversal
    if key=="Flow.keep":
        reject_mutation(c,"output",lambda f: f.escapes.remove(f.sites[0]))
    if key=="Flow.local":
        reject_mutation(c,"reuse",lambda f: f.reuse.clear())
    if key=="Flow.shared":
        reject_mutation(c,"reuse",lambda f: f.reuse.append((f.sites[-1],0,0)))
    if key=="Flow.duo":
        def swap_times(f):
            left,right = list(f.early)
            f.early[left],f.early[right] = f.early[right],f.early[left]
        reject_mutation(c,"early",swap_times)
    if key=="Flow.pipeline":
        assert all(a[3]==1 and a[2]==b[3]-1 for a,b in zip(stats,base))
    if key=="Flow.duo":
        assert stats[-1][4] < base[-1][4] and stats[-1][3]==3
    if key=="Flow.shared":
        assert all(a[1]==0 and a[2]==1 for a in stats)
    if key=="Flow.nested":
        assert all(a[1]==1 and a[3]==1 for a in stats)
    if key=="Flow.pick":
        assert c.entry.keep == []
    if key=="Flow.scratch":
        assert all(row[2]==1 for row in stats)
try:
    compile_file(flow,"Flow.delayed")
except Unsupported as ex:
    print("delayed rejected:",ex)
else:
    raise AssertionError("escaping closure accepted")
print(total,"cases, each with both native variants")
