"""Compare an interactive receiver with clean goals, including diagnostics."""
import json
from itertools import product, permutations
from pathlib import Path
from subprocess import Popen, PIPE, run
from tempfile import TemporaryDirectory

from b42_relations import BASE, SPEC, NAMES, expand
from b41_goals import VM

SRC = BASE/"Draft.yuta"
CMD = [VM,"draft",SPEC,SRC]
ROWS = ("A","A","B","B")


class Session:
    def __init__(self,*options):
        self.proc = Popen([*CMD,*options],stdin=PIPE,stdout=PIPE,text=True)
    def ask(self,*args,status):
        self.proc.stdin.write(json.dumps(args)+"\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        assert line, (args,self.proc.poll())
        r = json.loads(line)
        assert r["status"]==status,(args,r)
        return r
    def read(self):
        return self.ask("inspect",status="pending")
    def close(self):
        self.proc.stdin.close()
        assert not self.proc.stdout.read()
        assert self.proc.wait(timeout=10)==0
        self.proc.stdout.close()


def flat(pins):
    return [x for i,v in pins.items() for x in ("--set",NAMES[i],v)]


def clean(pins):
    p=run([VM,"goals",SPEC,SRC,*flat(pins)],text=True,capture_output=True,timeout=20)
    assert p.returncode in (1,3)
    return json.loads(p.stdout) if p.returncode==3 else None


def terms(tmp):
    # Independent CLI invocation per subset. Compare the complete raw report,
    # not only numbers of remaining completions.
    refs={}
    for row in product(*[(None,v,"src") for v in ROWS]):
        pins={i:v for i,v in enumerate(row) if v is not None}
        refs[frozenset(pins.items())]=clean(pins)
    assert len(refs)==81 and sum(v is not None for v in refs.values())==64
    s=Session()
    initial=s.read()
    assert initial["report"]==refs[frozenset()]
    counts=[0,0,0]
    for key,expected in refs.items():
        if expected is None:
            s.ask("commit","bad",*flat(dict(key)),status="rejected")
            assert s.read()==initial
            continue
        # Discard the process and reload only the explicit decisions.
        for i,v in sorted(key):
            s.ask("commit",str(i),*flat({i:v}),status="committed")
        save=tmp/"checkpoint.json"
        save.write_text(json.dumps(s.read()["checkpoint"]))
        resumed=Session("--resume",save)
        assert resumed.read()==s.read()
        pending=dict(key)
        for i,v in sorted(key):
            del pending[i]
            resumed.ask("withdraw",str(i),status="withdrawn")
            s.ask("withdraw",str(i),status="withdrawn")
            assert resumed.read()==s.read()
            assert resumed.read()["report"]==refs[frozenset(pending.items())]
        resumed.close()
        for order in permutations(sorted(key)):
            counts[0]+=1
            for undo in permutations(order):
                live={}
                for i,v in order:
                    live[i]=v
                    out=s.ask("commit",str(i),*flat({i:v}),status="committed")
                    assert out["report"]==refs[frozenset(live.items())]
                counts[1]+=1
                for i,v in undo:
                    del live[i]
                    out=s.ask("withdraw",str(i),status="withdrawn")
                    assert out["report"]==refs[frozenset(live.items())]
                    assert out["checkpoint"][1]==[[str(j),flat({j:w})] for j,w in live.items()]
                    counts[2]+=1
                assert s.read()==initial
    s.close()
    assert counts==[413,6145,23512]
    print("81 clean states, 64 viable, commit orders / order pairs / withdrawals",counts)


def evidence():
    s=Session()
    initial=s.read()
    count=0
    for i in (0,2):
        for a,b,c in product((None,ROWS[i],"src"),(None,ROWS[i],"src"),(None,"whole","fields")):
            flags=[["--set",NAMES[i],a],["--set",NAMES[i+1],b],["--binding",NAMES[i],c]]
            selected=[j for j,f in enumerate(flags) if f[-1]]
            for order in permutations(selected):
                live=[]
                for j in order:
                    # Independent oracle: filter original joint witnesses.
                    def matches(row,k):
                        return row[i+k if k<2 else 4+i//2]==flags[k][-1]
                    wanted={r for r in expand(initial["report"]["groups"])
                            if all(matches(r,k) for k in live+[j])}
                    before=s.read()
                    r=s.ask("commit",str(j),*flags[j],status="committed" if wanted else "rejected")
                    if not wanted:
                        assert s.read()==before
                        break
                    assert expand(r["report"]["groups"])==wanted
                    live.append(j)
                for j in list(live):
                    live.remove(j)
                    out=s.ask("withdraw",str(j),status="withdrawn")
                    actual=expand(out["report"]["groups"])
                    assert actual=={r for r in expand(initial["report"]["groups"])
                                    if all(matches(r,k) for k in live)}
                    count+=1
                assert s.read()==initial
    s.close()
    print("binding and term withdrawals checked against original joint rows",count)


def forced():
    s=Session()
    root=s.read()
    s.ask("commit","x","--set","?first","src",status="committed")
    before=s.read()["report"]["groups"]
    s.ask("commit","y","--set","?second","A",status="committed")
    after=s.read()["report"]["groups"]
    assert expand(before)==expand(after)
    assert before[0]["holes"][1]["state"]=="forced"
    assert after[0]["holes"][1]["state"]=="assigned"
    s.ask("withdraw","x",status="withdrawn")
    assert len(expand(s.read()["report"]["groups"]))==6
    s.ask("withdraw","y",status="withdrawn")
    s.ask("commit","x","--set","?first","src",status="committed")
    s.ask("withdraw","x",status="withdrawn")
    assert s.read()==root and len(expand(root["report"]["groups"]))==9
    s.ask("commit","xy","--set","?first","src","--binding","?second","whole",status="committed")
    s.ask("withdraw","xy",status="withdrawn")
    assert s.read()==root
    s.close()
    print("forced vs explicit: 9 vs 6; batch reversal passed")


def resume(tmp):
    save=tmp/"draft.json"
    def fail(kind,*opts,cmd=CMD):
        p=run([*cmd,*opts],input='["inspect"]\n',text=True,capture_output=True,timeout=10)
        assert p.returncode==(3 if kind=="unknown" else 1) and json.loads(p.stdout)["status"]==kind,p
    opts=["--protect-binding","?first"]
    s=Session(*opts)
    orig=s.read()
    x=["--set","?first","A"]
    y=["--set","?second","A"]
    for i,f in enumerate([x,y]):
        assert s.ask("check",str(i),*f,status="admissible")["checkpoint"]==orig["checkpoint"]
    assert s.read()==orig
    s.ask("commit","x",*x,status="committed")
    saved=s.read()
    s.ask("commit","y",*y,status="blocked")
    s.ask("commit","bad","--set","?third","B",*y,status="blocked")
    for args in [("commit","x",*y),("withdraw","z"),("commit","empty"),("commit","a","--set"),
                 ("commit","b","--binding","?second","bad"),("commit",42,*y)]:
        s.ask(*args,status="invalid")
    s.ask("commit","bad","--set","?other","A",status="rejected")
    assert s.read()==saved
    s.close()
    save.write_text(json.dumps(saved["checkpoint"]))
    retry=["--resume",save]
    s=Session(*opts,*retry)
    assert s.read()==saved
    s.ask("commit","y",*y,status="blocked")
    s.ask("withdraw","x",status="withdrawn")
    assert s.read()==orig
    s.ask("commit","y",*y,status="committed")
    s.close()
    fail("unknown","--max-rows","5")
    fail("stale",*retry)
    for i in [2,3]:
        cmd=CMD.copy()
        path=tmp/"edit.yuta"
        path.write_text(CMD[i].read_text()+"\n")
        cmd[i]=path
        fail("stale",*opts,*retry,cmd=cmd)
    basis,ds=saved["checkpoint"]
    for kind,changes in [("invalid",ds*2),("blocked",ds+[["y",y]]),
                         ("rejected",[["bad",["--set","?first","B"]]])]:
        save.write_text(json.dumps([basis,changes]))
        fail(kind,*opts,*retry)
    print("preview, stale proposals, atomic batches, protection, budget, resume and invalid checkpoints passed")


if __name__=="__main__":
    with TemporaryDirectory() as d:
        resume(Path(d))
    forced()
    evidence()
    with TemporaryDirectory() as d:
        terms(Path(d))
