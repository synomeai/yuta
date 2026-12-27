# REPO=<exp/careful-record, built> python3 flowtry.py Wc|Grep
import subprocess,random,re,pathlib,sys,os,tempfile
sys.setrecursionlimit(100000)
R=pathlib.Path(os.environ['REPO']);E=R/'Examples';Y=R/'.lake/build/bin/yuta';G=pathlib.Path(__file__).resolve().parent.parent;tmp=tempfile.TemporaryDirectory(dir=G); C=pathlib.Path(tmp.name)
base=['Word/Word.yuta','Word/Bytes.yuta','Outside/System.yuta','Outside/Tool.yuta','Outside/World.yuta']
st="Enough"
for _ in range(16): st=f"Next({st})"
obs=C/'FObs.yuta'; obs.write_text('''Library Observe {
  use Word; use Bytes; use System; use World; use Wanted; use Careful;
  data Case { Case(Bytes, Pieces, Steps); }
  data View { View(Turn, Bytes, Bytes, Byte); }
  fn go_(c: Case): View { match c { Case(a, p, n) => match play(n, begin(a, End), p) { At(s, f) => match f { Files(r, w, t, d, g) => View(turn(s), d, makes(a, r), code(a, r)); }; }; } }
}
''')
def by(b):
    r="End"
    for x in reversed(b): r=f"More({x}, {r})"
    return r
def unby(s): return bytes(int(x) for x in re.findall(r"More\((\d+),",s))
rnd=random.Random(3)
def flow(which):
    # Use the proved programs as-is, including the decimal formatter.
    wc=['Tool/Decimal.yuta', G/'Digits.yuta', 'Count/Count.yuta'] if which=='Wc' else []
    fs=base+wc+[G/f'{which}Wanted.yuta','Outside/Careful.yuta',G/'Flow.yuta',G/f'{which}Flow.yuta',obs]
    cases=[(b"",[]),(b"",[b"\n"]),(b"a",[b"a",b"\n",b"ba"]),(b"ab",[b"xa",b"b\ny",b"",b"ab"]),(b"",[b"a"])]
    for _ in range(300): cases.append((bytes(rnd.choices(b"ab",k=rnd.randrange(4))),[bytes(rnd.choices(b"ab \n\t",k=rnd.randrange(7))) for _ in range(rnd.randrange(6))]))
    ls=[]
    for a,ps in cases:
        p="Last"
        for b in reversed(ps): p=f"Piece({by(b)}, {p})"
        ls.append(f"Case({by(a)}, {p}, {st})")
    q=subprocess.run([Y,'run',*fs,'--','Observe.go_','-'],input="\n".join(ls)+"\n",capture_output=True,text=True,cwd=E,timeout=60,env=dict(os.environ,LEAN_NUM_THREADS='2'))
    assert q.returncode==0,(q.stdout[-600:],q.stderr[-600:])
    assert len(q.stdout.splitlines()) == len(cases)
    bad=0
    for (a,ps),l in zip(cases,q.stdout.splitlines()):
        data=b"".join(ps); m=re.match(r"View\(Stop\((\d+)\), (.*), (\d+)\)$",l)
        body=m[2]; d=0
        for i,ch in enumerate(body):
            d+=(ch=='(')-(ch==')')
            if d==0 and body[i:i+2]==', ': break
        got,want=unby(body[:i]),unby(body[i:])
        if which=='Wc': real=(0,b' '.join(str(n).encode() for n in (data.count(10),len(data.split()),len(data)))+b'\n')
        else:
            r=subprocess.run(["grep","-aF","-e",a],input=data,capture_output=True); real=(r.returncode,r.stdout)
        if (int(m[1]),got)!=real or (int(m[3]),want)!=real: bad+=1; print(which,a,ps,l[:200],real) if bad<4 else None
    print(which,len(cases),"inputs in pieces,",bad,"differ")
    if bad: raise SystemExit(1)
flow(sys.argv[1])
