"""python3 Tests/random_build.py SEED FROM TO [--jobs 4]
Random programs FROM..TO-1 of SEED: `yuta run`, the WebAssembly of `yuta build`
in Node 22+ and an evaluator in Python must agree (see Tests/random_defs.py).
A program is given by SEED and its number, so ranges can be shared between
machines. Needs `lake build yuta`. About a second per program and job.
A wrong answer returns 2 at once; a refusal is counted by its reason.
What was printed is in .work/random/log.
"""
import argparse
from collections import Counter
import concurrent.futures
import json
from pathlib import Path
import re
import subprocess
import sys
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT/".work/random/log"
SLICE = 120
stop = threading.Event()


def work(seed, start, end):
    """The counts of these programs, over as many processes as time limits need."""
    total,reasons = Counter(),Counter()
    at = start
    while at<end and not stop.is_set():
        p = subprocess.run([sys.executable,"Tests/random_defs.py",str(seed),str(end-at),"--start",str(at)],
                           cwd=ROOT,capture_output=True,text=True)
        out = p.stdout+p.stderr
        with (LOG/f"{seed}-{start}.txt").open("a") as f:
            f.write(out)
        if p.returncode==2:
            stop.set()
            total["wrong"] += 1
            print("\n".join(line for line in out.splitlines() if message(line)),flush=True)
            return total,reasons
        row = next((json.loads(line) for line in out.splitlines() if line.startswith('{"counts"')),None)
        cut = re.search(r"^stopped before (\d+)",out,re.M)
        if row:
            total.update({k:v for k,v in row["counts"].items() if not k.startswith("mode.")})
            total["programs"] += row["programs"]
            reasons.update(row["reasons"])
            at = int(cut[1]) if cut else end
        else:
            # The deadline came inside a batch: count what was compared before.
            done = re.findall(r"^through (\d+) ok (\d+) pairs (\d+)",out,re.M)
            new = int(done[-1][0])+1 if done else at
            if new==at:
                total["unfinished"] += min(12,end-at)
                print("unfinished",seed,at,out[-300:],flush=True)
                new = min(at+12,end)
            else:
                total.update(programs=new-at,ok=int(done[-1][1]),pairs=int(done[-1][2]))
                reasons.update(re.findall(r"^((?:build|run|both|trap|timeout|memory|invalid) .*?) python3",out,re.M))
            at = new
    return total,reasons


def message(line):
    return not line.startswith(("through","{"))


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("seed",type=int)
    p.add_argument("start",type=int)
    p.add_argument("end",type=int)
    p.add_argument("--jobs",type=int,default=4)
    a = p.parse_args()
    if not 0<=a.start<a.end or a.jobs<1:
        p.error("invalid range")
    LOG.mkdir(parents=True,exist_ok=True)
    begin = time.monotonic()
    total,reasons = Counter(),Counter()
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        parts = [pool.submit(work,a.seed,i,min(i+SLICE,a.end)) for i in range(a.start,a.end,SLICE)]
        for part in concurrent.futures.as_completed(parts):
            t,r = part.result()
            total.update(t)
            reasons.update(r)
            print(f"{total['programs']}/{a.end-a.start} ok {total['ok']} pairs {total['pairs']}",flush=True)
    print(json.dumps(dict(seed=a.seed,start=a.start,end=a.end,counts=total,reasons=reasons,
                          seconds=round(time.monotonic()-begin))),flush=True)
    if total["wrong"]:
        return 2
    return int(any(total[k] for k in ("run","both","trap","timeout","memory","invalid","unfinished")))


if __name__=="__main__":
    sys.exit(main())
