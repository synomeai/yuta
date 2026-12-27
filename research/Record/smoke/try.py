# REPO=<exp/careful-record, built> CLAIM5=<research/Outside/claim5 of exp/outside-careful> python3 try.py [NAME ...]
import itertools,subprocess,re,pathlib,sys,os,tempfile
H=pathlib.Path(__file__).resolve().parent; R=pathlib.Path(os.environ['REPO']); E=R/'Examples'; Y=R/'.lake/build/bin/yuta'; C=pathlib.Path(tempfile.mkdtemp()); G5=pathlib.Path(os.environ['CLAIM5'])
ANY="  data Good(m: Moment, arg: Bytes, old: Bytes) { Any(m: Moment, arg: Bytes, old: Bytes): Good(m, arg, old); }\n}\n"
copy=open(H/'CopyDraft.yuta').read().rstrip()[:-1]
def ch(*ps):
    t=copy
    for a,b in ps:
        assert a in t,a; t=t.replace(a,b)
    return t
cut=lambda f: open(G5/f).read().split("  fn makes")[0]
tools={
 'Copy':copy,
 # reads all first; a failed read ends at once
 'Hasty':'''Impl T : Careful {
  data State { Reading(Bytes); Writing(Bytes); Closing; Dropping; Ended(Byte); }
  fn start(arg) { Reading(End) }
  fn turn(s) { match s { Reading(a) => Ask(Read); Writing(a) => Ask(Write(a)); Closing => Ask(Commit); Dropping => Ask(Discard); Ended(n) => Stop(n); } }
  fn next(s, r) { match s {
    Reading(a) => match r { Got(b) => Reading(cat(a, b)); Eof => Writing(a); _ => Ended(1); };
    Writing(a) => match r { Done => Closing; _ => Dropping; };
    Closing => match r { Done => Ended(0); Failed => Dropping; _ => Ended(2); };
    Dropping => Ended(1); Ended(n) => Ended(n); } }
''',
 # never gives up: asks again, and starts the output anew
 'Again':'''Impl T : Careful {
  data State { Reading(Bytes); Writing(Bytes); Closing(Bytes); Wiping(Bytes); Ended(Byte); }
  fn start(arg) { Reading(End) }
  fn turn(s) { match s { Reading(a) => Ask(Read); Writing(a) => Ask(Write(a)); Closing(a) => Ask(Commit); Wiping(a) => Ask(Discard); Ended(n) => Stop(n); } }
  fn next(s, r) { match s {
    Reading(a) => match r { Got(b) => Reading(cat(a, b)); Eof => Writing(a); _ => Reading(a); };
    Writing(a) => match r { Done => Closing(a); _ => Wiping(a); };
    Closing(a) => match r { Done => Ended(0); Failed => Wiping(a); _ => Wiping(a); };
    Wiping(a) => Writing(a); Ended(n) => Ended(n); } }
''',
 'Swap':ch(("Ended(0)","Ended(9)"),("Ended(1)","Ended(0)"),("Ended(9)","Ended(1)")),
 'Other':ch(("Ended(0)","Ended(42)")),
 'Vague':ch(("Ended(1)","Ended(2)")),
 'Dirty':ch(("Dropping => Ask(Discard)","Dropping => Stop(1)")),
 'Stall':ch(("Dropping => Ended(1)","Dropping => Dropping")),
 'Gate':cut('Gate.yuta'),'Blank':cut('Blank.yuta'),'Erase':cut('Erase.yuta'),
 'Idle':ch(("fn start(arg) { Reading }","fn start(arg) { Ended(1) }")),
}
A=dict(W="Works",H="Hands(More(7,End))",E="Hands(End)",B="Breaks(More(7,End))",L="Quiet(0)",D="Quiet(1)")
hs=["".join(c) for n in range(5) for c in itertools.product(A,repeat=n)]
def nest(h):
    r="Now"
    for c in h: r=f"Then({r},{A[c]})"
    return r
def run(fs,fn,lines):
    p=subprocess.run([Y,'run',*fs,'--',fn,'-'],input="\n".join(lines)+"\n",capture_output=True,text=True,cwd=E)
    assert p.returncode==0,(p.stdout[-500:],p.stderr[-800:])
    out=p.stdout.splitlines(); assert len(out)==len(lines),out[:3]; return out
def parse(l):
    t,f=l.removeprefix("View(").rsplit(", Files(",1)
    f=f.removesuffix("))").replace("End","").replace(")",""); f=re.sub(r"More\((\d+), ",r"\1",f)
    return (t,*f.split(", "))
(C/'Spec.yuta').write_text((E/'Outside/Careful.yuta').read_text().split('  // What is true at every')[0]+'}\n')
steps="Enough"
for _ in range(14): steps=f"Next({steps})"
P={"":"Last","7":"Piece(More(7,End),Last)","77":"Piece(More(7,End),Piece(More(7,End),Last))","e":"Piece(End,Last)"}
for name,body in tools.items():
    if len(sys.argv)>1 and name not in sys.argv[1:]: continue
    f=C/f'{name}.yuta'; f.write_text(body+'}\n')
    fs=['Word/Word.yuta','Word/Bytes.yuta','Outside/System.yuta','Outside/World.yuta','Copy/Wanted.yuta',C/'Spec.yuta',f,H/'Obs.yuta']
    bad={}
    def told(v):
        t,r,w,tmp,d,g=v; before=d=='9'; after=w=='1' and d==r
        if t.startswith('Ask'): return before or after
        return t=='Stop(0)' and after and tmp=='' or t=='Stop(1)' and before and g!='Well' and tmp=='' or t=='Stop(2)' and g=='Unheard' and (before or after)
    for h,l in zip(hs,run(fs,'Observe.now',[nest(h) for h in hs])):
        if not told(parse(l)): bad.setdefault('tells',(h,l))
    q=[(h,p) for h in hs if len(h)<4 for p in P]
    for (h,p),l in zip(q,run(fs,'Observe.then',[f"Case({nest(h)}, {P[p]})" for h,p in q])):
        v=parse(l)
        if v[0].startswith('Ask'): bad.setdefault('ends',(h,p,l))
        if h=='' and not (v==('Stop(0)',p.replace('e',''),'1','',p.replace('e',''),'Well')): bad.setdefault('finishes',(p,l))
    print(name,'ok' if not bad else bad,flush=True)
