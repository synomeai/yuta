"""python3 Tests/random_wasm.py SEED COUNT [--start PROGRAM] [--inputs N]
COUNT is the number of programs. Example long slice (about 16k pairs):
python3 Tests/random_wasm.py 2718 36 --inputs 512 --measure
Replay just input J of program I: python3 Tests/random_wasm.py 2718 1 --start I --input J
Add --mix to compose the ten original generators with typed terms, also on replay.
Use --ordered for three distinct U64 arguments. Include this flag on replay.
Deep and inline use at most four inputs per program. Default: fixed smoke suite. Needs yuta, Node 22+ and, for --measure, yuta-wasm.rsp.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import tempfile
import time

import typed_random as base
from build_scale import extract
from random_terms import SHAPES, make, render, typed

WORK = base.ROOT/".work/random"
REPORT = WORK
YUTA = base.BIN/"yuta"
EDGES = base.EDGES + [2**64, 2**64+1]
OUTCOMES = "ok wrong build run both trap timeout invalid".split()


@dataclass
class Input(base.Case):
    ordered: bool = False

    def words(self):
        if self.ordered:
            return [self.x,(self.x+1)&base.MAX,(self.x+257)&base.MAX]
        return [self.x]

    def stdin(self):
        row = self.line(0).split("\t")[1]
        return "\t".join([row,*map(str,self.words())])+"\n"


def ordered_source(source):
    return source.rsplit("}",1)[0]+"""
  fn ordered(a: Bytes, x: U64, y: U64, z: U64): U64 {
    add(go(a,x),sub(add(y,y),z)) }
}
"""


def sample(seed,i,j,mix=False,ordered=False):
    r = random.Random(f"input/{seed}/{i}/{j}")
    x = EDGES[j] if j<len(EDGES) else r.getrandbits(64)
    if j==0:
        row = []
    elif j<=3:
        row = [[0],[1],[255]][j-1]
    elif j<8:
        row = [255]*(j+11)+[0]
    elif mix and j in (10,11,12):
        # U64 numerals stop at MAX. Also pass the full 65-bit input in Bytes.
        row = list(x.to_bytes(9,"big"))
    elif j==13 and i==3:
        row = [1]*20000+[0]
    else:
        n = r.choice([0,1,2,3,4,5,7,8,15,16,17,33])
        row = [r.randrange(256)]*n if j%4==0 else list(r.randbytes(n))
    return Input(i,SHAPES[i%len(SHAPES)],"",row,x & base.MAX,ordered=ordered)


def invoke(cmd,stdin=""):
    if shutil.disk_usage(WORK).free < 5*1024**3:
        raise SystemExit("less than 5 GiB free")
    if time.monotonic() >= base.DEADLINE:
        raise SystemExit("slice deadline")
    try:
        return base.run(cmd,stdin,True)
    except RuntimeError as e:
        return (124 if "time limit" in str(e) else 125),"",str(e)


def compare(d,source,name,inputs,measure=False):
    src,out,wasm = d/"Case.yuta",d/"out",d/"out.wasm"
    src.write_text(ordered_source(source) if inputs[0].ordered else source)
    out.unlink(missing_ok=True)
    files = [*base.WORD,src]
    stdin = "".join(c.stdin() for c in inputs)
    r,expected,er = invoke([YUTA,"run",*files,"--",name,"-"],stdin)
    b,_,eb = invoke([YUTA,"build",*files,"--",out,"--",name])
    hits = Counter()
    if b or r:
        # A single rejected argument or runtime failure must not hide its siblings.
        if r and len(inputs)>1 and (not b or expected):
            return split(d,source,name,inputs,measure)
        msg = "\n".join(line for line in (er+"\n"+eb).splitlines()
                          if not line.startswith("experimental:")).strip()
        if max(b,r)>1:
            status = "timeout" if 124 in (b,r) else "trap"
        elif b and r:
            checked,_,msg2 = invoke([YUTA,*files])
            status = {0:"both",1:"invalid",124:"timeout"}.get(checked,"trap")
            msg = msg2 or msg
        else:
            status = "build" if b else "run"
        return hits,[(status,msg)]*len(inputs)
    code,layout = extract(out)
    wasm.write_bytes(code)
    reuse = layout["reuse"]
    hits["reuse"] = int(bool(reuse["direct"]+reuse["workers"]))
    if measure:
        code,raw,reason = invoke([d/"rows","--detail",*files,"--",name])
        if code:
            raise RuntimeError(f"coverage probe for {name}: {reason}")
        many,tail,table,limit,helper = json.loads(raw)
        hits.update(tail=int(tail),table=int(table),many=int(bool(many)),limit=int(limit),helper=int(helper))
    data = json.dumps([[0,c.row,*map(str,c.words())] for c in inputs])
    st,actual,err = invoke(["node","--max-old-space-size=1024","-e",base.NODE,wasm,name],data)
    if st:
        if len(inputs)>1:
            return split(d,source,name,inputs,measure)
        return hits,[("timeout" if st==124 else "trap",err)]*len(inputs)
    if len(expected.splitlines())!=len(inputs) or len(actual.splitlines())!=len(inputs):
        if len(inputs)>1:
            return split(d,source,name,inputs,measure)
        return hits,[("trap","missing or extra output")]
    results = []
    for want,line in zip(expected.splitlines(),actual.splitlines(),strict=True):
        got,used = json.loads(line)
        results.append(("trap",got) if used is None else
                       ("ok" if int(want)==int(got) else "wrong",(int(want),int(got))))
    return hits,results


def split(d,source,name,inputs,measure):
    mid = len(inputs)//2
    a,left = compare(d,source,name,inputs[:mid],measure)
    b,right = compare(d,source,name,inputs[mid:],measure)
    return a | b, left+right


def judge(result,c,term):
    status,detail = result
    if term and status in ("ok","wrong"):
        python = term.value(c.row,c.x)
        if c.ordered:
            _,y,z = c.words()
            python = (python+2*y-z)&base.MAX
        if python!=detail[0]:
            status = "wrong"
        detail = (*detail,python)
    return status,detail


def reduce_wrong(d,seed,i,c,source,name,term):
    # Only keep reductions that still certify and reproduce the same disagreement.
    end = min(base.DEADLINE-5,time.monotonic()+90)
    def mismatch(s,t):
        if time.monotonic()>end:
            return False
        return judge(compare(d,s,name,[c])[1][0],c,t)[0]=="wrong"
    width = len(c.row)
    while width:
        pos = 0
        while pos+width<=len(c.row) and time.monotonic()<end:
            old = c.row
            c.row = old[:pos]+old[pos+width:]
            if not mismatch(source,term):
                c.row = old
                pos += width
        width //= 2
    for v in (0,1,255,256):
        if v<c.x:
            old,c.x = c.x,v
            if not mismatch(source,term):
                c.x = old
    if term and term.args:
        defs,_ = typed(seed,i,c.kind)
        while True:
            smaller = next((u for u in term.simpler() if mismatch(render(defs,u),u)),None)
            if not smaller:
                break
            term,source = smaller,render(defs,smaller)
    for line in source.splitlines(True):
        if line.strip().startswith(("fn ","data ","type ")) and "fn go(" not in line:
            trial = source.replace(line,"",1)
            if mismatch(trial,term):
                source = trial
    (REPORT/"Small.yuta").write_text(ordered_source(source) if c.ordered else source)
    (REPORT/"Small.in").write_text(c.stdin())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed",type=int,nargs="?",default=17)
    p.add_argument("count",type=int,nargs="?",default=len(SHAPES))
    p.add_argument("--start",type=int,default=0)
    p.add_argument("--input",type=int)
    p.add_argument("--inputs",type=int,default=8)
    p.add_argument("--smoke",action="store_true",help="55 second deadline")
    p.add_argument("--ordered",action="store_true")
    p.add_argument("--mix",action="store_true")
    p.add_argument("--measure",action="store_true")
    args = p.parse_args()
    if min(args.count,args.inputs)<1 or min(args.start,args.input or 0)<0:
        p.error("invalid range")
    start = time.monotonic()
    base.DEADLINE = start+(55 if args.smoke else 275)
    WORK.mkdir(parents=True,exist_ok=True)
    counts,coverage = defaultdict(Counter),defaultdict(Counter)
    reasons = Counter()
    if shutil.disk_usage(WORK).free < 5*1024**3:
        raise SystemExit("less than 5 GiB free")
    with tempfile.TemporaryDirectory(dir=WORK) as folder:
        d = Path(folder)
        os.environ.update(TMPDIR=folder,LEAN_NUM_THREADS="2",LEAN_PATH=str(base.ROOT/".lake/build/lib/lean"))
        if args.measure:
            base.probe(d)
        for i in range(args.start,args.start+args.count):
            kind = SHAPES[i%len(SHAPES)]
            flags = (" --mix" if args.mix else "") + (" --ordered" if args.ordered else "")
            replay = f"python3 Tests/random_wasm.py {args.seed} 1 --start {i}{flags}"
            n = min(4,args.inputs) if kind in ("deep","inline") else args.inputs
            js = [args.input] if args.input is not None else range(n)
            cases = [sample(args.seed,i,j,args.mix,args.ordered) for j in js]
            try:
                _,source,name,term = make(args.seed,i,args.mix)
            except (ValueError,IndexError,KeyError,RecursionError) as exc:
                print("invalid",replay,"--input",js[0],exc,flush=True)
                counts[kind]["invalid"] += len(cases)
                reasons[f"invalid-{type(exc).__name__}"] += len(cases)
                continue
            if args.ordered:
                name = name.removesuffix(".go")+".ordered"
            hits,rs = compare(d,source,name,cases,args.measure)
            coverage[kind].update(hits)
            coverage[kind]["programs"] += 1
            for j,c,result in zip(js,cases,rs,strict=True):
                status,detail = judge(result,c,term)
                counts[kind][status] += 1
                if status=="ok":
                    continue
                cmd = f"{replay} --input {j}"
                if status=="wrong":
                    with (REPORT/"found.txt").open("a") as f:
                        print(f"誤答候補 {kind} {cmd} {detail}",file=f)
                    print(status,cmd,detail,flush=True)
                    reduce_wrong(d,args.seed,i,c,source,name,term)
                    return 1
                reason = re.sub(r"\d+|/[^ ]*Case.yuta","#",str(detail).strip().split("\n")[0])
                key = status+"-"+reason
                if not reasons[key]:
                    print(status,cmd,detail,flush=True)
                reasons[key] += 1
                # Truncating diagnostics can merge unrelated refusals.
                tag = hashlib.sha256(key.encode()).hexdigest()[:16]
                path = WORK/f"{status}-{tag}.txt"
                example = (ordered_source(source) if c.ordered else source)+"\n"+c.stdin()
                if not path.exists() or len(path.read_text().partition("python3 Tests/")[0]) > len(example):
                    path.write_text(example+cmd+"\n"+str(detail))
            print(i,kind,dict(counts[kind]),dict(hits),flush=True)
    totals = {k:sum(row[k] for row in counts.values()) for k in OUTCOMES}
    print(json.dumps(dict(counts=counts,coverage=coverage,reasons=reasons,totals=totals,
                          seconds=round(time.monotonic()-start,2))),flush=True)
    return int(bool(reasons))

if __name__=="__main__":
    raise SystemExit(main())
