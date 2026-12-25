"""Real yuta4 and yuta decisions, then exhaustive finite change comparisons."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research" / "scripts"))
from revision import Result, Rule, verify

BIN=ROOT/".lake/build/bin"
SOURCE=(ROOT/"research/RequirementCodec.yuta").read_text()
Q=ROOT/"Examples/B43/Queue"
BODY=(Q/"Preview/Impl.yuta").read_text()
TWIST="split(p,w: Pair(A),l,r,pack(Pair(A),r,l))"
EDIT=SOURCE.replace("fn encode(A,p) { p }","fn encode(A,p) { "+TWIST+" }")
assert EDIT!=SOURCE

def cli(*args):
    out=run(args,capture_output=True,text=True,timeout=20)
    assert out.returncode in (0,1) and "budget" not in out.stderr
    return (out.returncode,out.stdout,out.stderr)

def label(row):
    return Result("rejected",row[2]) if row[0] else Result("ok",row[1])

def oracle(d):
    # These tables contain actual verifier outcomes. They are fixed before
    # the graph experiment; graph counts do not measure compiler speed.
    codec={}
    for text in (SOURCE,EDIT):
        file=d/"Codec.yuta"
        file.write_text(text)
        for w,r,p in product(("Save","SaveRev"),("Read","ReadRev"),
                             ("Both","Mixed","MixedRev","Rev")):
            a=label(cli(BIN/"yuta4","--fuel","64","Codec","Impl."+w,
                        "Impl."+r,"Proof."+p,"--",file))
            codec[text,w,r,p]=a
            right={("Save","Read"):"Both",("Save","ReadRev"):"Mixed",
                   ("SaveRev","Read"):"MixedRev",("SaveRev","ReadRev"):"Rev"}
            assert (a.tag=="ok")==((w=="SaveRev" or text==EDIT)==(r=="ReadRev")
                                    and right[w,r]==p)
    q={}
    for body in (BODY,BODY.replace("Busy(current, incoming)","Busy(incoming, current)")):
        impl=d/"Queue.yuta"
        impl.write_text(body)
        q[body]=label(cli(BIN/"yuta","verify",Q/"Spec.yuta",impl,Q/"Preview/Proof.yuta"))
        assert (q[body].tag=="ok")==(body==BODY)
    return codec,q

def graph(codec,q):
    # Constraints and selections survive suspension. The client relies only
    # on the law, whereas the linked artifact retains provider identity.
    def linked(t,w,r,p):
        ans=codec[t,w,r,p]
        return Result("ok",(t,w,r,p)) if ans.tag=="ok" else ans
    rules=(
        Rule("codec",("text","write","read","proof"),
             linked),
        Rule("law",("codec",),lambda _:Result("ok","Codec.inverse")),
        Rule("client",("law",),lambda l:Result("ok",("assumes",l))),
        Rule("queue",("queueBody",),lambda b:q[b]),
        Rule("bundle",("codec","client","queue"),lambda *a:Result("ok",a)))
    return rules

def experiment(codec,q):
    rules=graph(codec,q)
    keys=("text","write","read","proof","queueBody")
    domains=((SOURCE,EDIT),(None,"Save","SaveRev"),(None,"Read","ReadRev"),
             (None,"Both","Mixed","MixedRev","Rev"),(None,*q))
    states=list(product(*domains))
    choices=lambda s:{k:v for k,v in zip(keys,s) if v is not None}
    cold={s:verify(rules,choices(s))[:2] for s in states}
    total=withdrawals=hits=0
    for s in states:
        _,prior=cold[s]
        for i,domain in enumerate(domains):
            for v in domain:
                if s[i]==v: continue
                t=s[:i]+(v,)+s[i+1:]
                out,snap,reused=verify(rules,choices(t),prior)
                assert (out,snap)==cold[t]
                assert verify(rules,choices(s),snap)[:2]==cold[s]
                total+=1
                withdrawals+=v is None
                hits+=len(reused)
    print(len(states),"snapshots",total,"single changes and reversals",withdrawals,
          "withdrawals",hits,"reused rule results of",total*len(rules))

    old=(SOURCE,"Save","Read","Both",BODY)
    out,prior=cold[old]
    assert out["bundle"].tag=="ok"
    dropped=choices(old)
    del dropped["write"]
    wait,snap,h=verify(rules,dropped,prior)
    assert wait["proof"]==out["proof"] and wait["read"]==out["read"]
    assert wait["codec"]==Result("waiting",("write",)) and "queue" in h
    assert wait["bundle"].tag=="waiting"
    assert verify(rules,choices(old),snap)[:2]==cold[old]
    # Same provider name, different body. A name-only key would accept.
    changed=(EDIT,*old[1:])
    assert cold[changed][0]["codec"].tag=="rejected"
    # Restoring with a different provider keeps the text of the old
    # certificate, but it cannot be used against the new implementation.
    stale={**dropped,"write":"SaveRev"}
    assert verify(rules,stale,snap)[0]["codec"].tag=="rejected"
    replacement=(SOURCE,"SaveRev","ReadRev","Rev",BODY)
    new,_,reuse=verify(rules,choices(replacement),prior)
    assert new["bundle"].tag=="ok" and out["bundle"]!=new["bundle"]
    assert set(reuse)=={"client","queue"}
    print("withdraw, suspend, restore, stale proof, same-name edit, atomic exchange passed")
    # Local inverse for both codecs does not imply cross-version reads.
    assert codec[SOURCE,"Save","ReadRev","Mixed"].tag=="rejected"
    assert codec[SOURCE,"SaveRev","Read","MixedRev"].tag=="rejected"
    print("inverse holds for two pairs but both cross-reads fail")

def extract(codec):
    # Extract the coarsest encoder interface preserving all legal reader
    # choices within this finite library. A proof must exist in the library.
    enc=("Save","SaveRev")
    dec=("Read","ReadRev")
    def residual(w):
        return frozenset(r for (t,x,r,_),ans in codec.items()
                         if t==SOURCE and x==w and ans.tag=="ok")
    profiles={w:residual(w) for w in enc}
    assert all(profiles.values())
    assert len(set(profiles.values()))==2
    relation={(w,r) for w in enc for r in profiles[w]}
    assert len(relation)==2 and len(set(product(enc,dec))-relation)==2
    # Eliminating 'reader' before observing the client reduces both to True.
    assert len({bool(v) for v in profiles.values()})==1
    assert {w for w in enc if "Read" in profiles[w]}=={"Save"}
    print("inferred reader classes",[(w,sorted(v)) for w,v in profiles.items()])

def boundaries():
    # A formerly absent source is also a dependency. An unrelated node
    # retains its answer. Rejected and missing are different states.
    rules=(Rule("pair",("x","y"),lambda x,y:Result("ok",(x,y))),)
    _,cache,_=verify(rules,{"x":1})
    out,_,hits=verify(rules,{"x":1,"y":2},cache)
    assert out["pair"]==Result("ok",(1,2)) and not hits
    for bad in [(Rule("cycle",("cycle",),lambda x:x),),rules*2]:
        try:
            verify(bad,{})
        except ValueError:
            pass
        else:
            raise AssertionError("invalid graph accepted")

def live_replay(d,q):
    # Run the actual binaries on each cache miss, separate from the finite table.
    class Live:
        def __init__(self):
            self.calls=0
        def __getitem__(self,key):
            self.calls+=1
            if isinstance(key,tuple):
                text,w,r,p=key
                file=d/"Live.yuta"
                file.write_text(text)
                return label(cli(BIN/"yuta4","--fuel","64","Codec","Impl."+w,
                                 "Impl."+r,"Proof."+p,"--",file))
            file=d/"Page.yuta"
            file.write_text(key)
            return label(cli(BIN/"yuta","verify",Q/"Spec.yuta",file,Q/"Preview/Proof.yuta"))
    cold,warm=Live(),Live()
    reference,incremental=graph(cold,cold),graph(warm,warm)
    old=dict(text=SOURCE,write="Save",read="Read",proof="Both",queueBody=BODY)
    gone={k:v for k,v in old.items() if k!="write"}
    replacement={**old,"write":"SaveRev","read":"ReadRev","proof":"Rev"}
    bad=next(k for k in q if k!=BODY)
    events=[old,gone,old,{**old,"text":EDIT},old,replacement,
            {**replacement,"queueBody":bad},replacement,old]
    last=None
    for state in events:
        fresh,_,_=verify(reference,state)
        out,last,_=verify(incremental,state,last)
        assert out==fresh
    assert warm.calls<cold.calls
    print("live trace",len(events),"fresh calls",cold.calls,"local calls",warm.calls)

if __name__=="__main__":
    with TemporaryDirectory() as d:
        codec,q=oracle(Path(d))
        experiment(codec,q)
        extract(codec)
        boundaries()
        live_replay(Path(d),q)
