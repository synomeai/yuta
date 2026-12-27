"""Run from SHR on Darwin with e.g. examples auto ms or slow 3 ms.

m uses ../MN and s uses SHR. Alternate the order after every pair.
auto chooses a repetition count from the first three baseline CPU times.
examples extend ms FILE adds runs up to 51 pairs for cases under 0.1 CPU s
in FILE. Append the new records to the original ones before summarizing.
"""
from pathlib import Path
import ctypes, json, os, subprocess, sys, time

root = Path('Examples')
work = Path('.work')
work.mkdir(exist_ok=True)
os.environ.update(LEAN_NUM_THREADS='2', TMPDIR=str(work.resolve()))
lib = ctypes.CDLL('/usr/lib/libproc.dylib')
def rss(pid):
    info = (ctypes.c_uint64*32)()
    return info[1] if lib.proc_pidinfo(pid,4,0,ctypes.byref(info),ctypes.sizeof(info)) > 0 else 0

def measure(binary, args, limit, memory=1600000000):
    start = time.monotonic()
    with (work/'stdout').open('wb') as out, (work/'stderr').open('wb') as err:
        with subprocess.Popen([binary, *args], stdout=out, stderr=err) as p:
            reason = ''
            while True:
                pid, status, usage = os.wait4(p.pid, os.WNOHANG)
                if pid: break
                if time.monotonic()-start > limit: reason = 'time'
                if rss(p.pid) > memory: reason = 'rss'
                if reason:
                    p.kill()
                    pid, status, usage = os.wait4(p.pid, 0)
                    break
                time.sleep(.01)
            p.returncode = os.waitstatus_to_exitcode(status)
    # Preserve CR, LF and all other bytes in output comparisons.
    return [reason or p.returncode, usage.ru_utime + usage.ru_stime, usage.ru_maxrss,
            time.monotonic()-start, (work/'stdout').read_bytes().decode(), (work/'stderr').read_bytes().decode()]

def files(group):
    return [i if i in ['exchange','--'] else str(root/(i+'.yuta')) for i in group.split()]

def examples():
    for f in sorted(root.glob('*.yuta')) + sorted((root/'Data').glob('*.yuta')):
        yield [str(f)]
    for folder, parts in [
        ('Bounded',['Line History Client','Halves History Client','Rotation Proof History Client']),
        ('Box',['Twice Client']), ('Codegen',['Direct Proof']), ('Format',['Direct','Draft','Rebuild']),
        ('Frame',['Direct','Routed']), ('Lexer',['Direct Proof']), ('Loans',['Shelf Promises Client','Slips Promises Client']),
        ('Machine',['Counter']), ('Policy',['High','Low','Recent']), ('Queue',['Chain Client','Tagged Client']),
        ('Sort',['Direct Order'])]:
        for part in parts:
            yield files(' '.join(folder+'/'+f for f in ['Spec',*part.split()]))
    for part in ['Brackets Descent DescentProof','Yuta YutaSets Syntax YutaAction Machine MachineProof']:
        yield files(' '.join('Parser/'+f for f in ('Grammar Action Sets Lookahead Spec '+part).split()))
    yield files('exchange Queue/Spec Queue/Chain -- Queue/Spec Queue/Tagged -- Queue/Move')
    yield files('Word/Word Word/Bytes Copy/Work Copy/Limits')
    for part in ['Copy/Wanted Outside/Careful Copy/Copy Copy/Safe','Tool/Talk Tool/Steps Count/Count Tool/Decimal Tool/Wc','Tool/Talk Tool/Steps Tool/Grep']:
        yield files('Word/Word Word/Bytes Outside/System Outside/Tool Outside/World '+part)

def slow():
    for f in sorted((work/'research/Slow').rglob('*.yuta')):
        yield (files('Word/Word Word/Bytes Tool/Decimal') if 'use Decimal' in f.read_text() else []) + [str(f)]
    for f in ['tree40','head40','growth']:
        yield [str(work/(f+'.yuta'))]

def prepare():
    for f in subprocess.check_output(['git','ls-tree','-r','--name-only','origin/exp/slow-check','research/Slow'],text=True).splitlines():
        if f.endswith('.yuta'):
            (work/f).parent.mkdir(exist_ok=True,parents=True)
            (work/f).write_bytes(subprocess.check_output(['git','show','origin/exp/slow-check:'+f]))
    for kind,n,x in [('tree',16,'x'),('head',19,'Z')]:
        t=(work/('research/Slow/'+kind+'.yuta')).read_text()
        for f in ['d','e']:
            t=t.replace((f+'(')*n+x+')'*n,(f+'(')*40+x+')'*40)
        (work/(kind+'40.yuta')).write_text(t)
    t='Library G { data T { Z; P(T,T); } fn f0(x: T): T { x }\n'
    for i in range(1,19):
        t+=f'fn f{i}(x: T): T {{ P(f{i-1}(P(Z,x)), f{i-1}(P(P(Z,Z),x))) }}\n'
    (work/'growth.yuta').write_text(t+'law go: f18(Z) == f18(Z) { refl } }\n')

if __name__=='__main__':
    if sys.argv[1]=='slow': prepare()
    cases=list(examples())
    assert not set(map(str,root.rglob('*.yuta')))-set(sum(cases,[]))
    extend = sys.argv[2] == 'extend'
    if extend:
        from summarize import load, stats
        past = load(sys.argv[4])
    for n,args in enumerate(cases if sys.argv[1]=='examples' else slow()):
        first = 0
        if extend:
            baseline_runs = past[tuple(args)]['m']
            if stats(baseline_runs)[0] >= .1:
                continue
            first = len(baseline_runs)
        elif len(sys.argv)>4 and not any(s in args[-1] for s in sys.argv[4:]):
            continue
        auto = sys.argv[2] == 'auto'
        count = 51 if extend else 15 if auto else int(sys.argv[2])
        baseline = []
        for i in range(first, count):
            if auto and i == 3:
                t = sorted(baseline)[1]
                count = 15 if t < .05 else 7 if t < 1 else 3
            if i >= count:
                break
            pair={}
            for mode in sys.argv[3][::(-1 if i%2 else 1)]:
                binary=('../MN/' if mode=='m' else '')+'.lake/build/bin/yuta'
                result=(measure(binary,args,480,2400000000) if sys.argv[1]=='examples'
                        else measure(binary,args,50))
                print(json.dumps([n,args,i,mode,*result]),flush=True)
                pair[mode]=result
                if mode == "m": baseline.append(result[1])
            if len(pair)==2 and all(type(x[0]) is int for x in pair.values()):
                for col in (0,4,5):
                    assert pair['m'][col]==pair['s'][col], args
