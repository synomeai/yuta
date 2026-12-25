"""Run from any directory after building the existing yuta CLI and libraries."""
from pathlib import Path
import os, subprocess, sys, tempfile, statistics
root=Path(__file__).resolve().parents[2]

def main():
    if not (root/'.lake/build/bin/yuta-old').exists():
        sys.exit('Build yuta first')
    with tempfile.TemporaryDirectory() as d:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([d,str(root/'.lake/build/lib/lean')]))
        def lean(name,build=False):
            print('Checking', name, flush=True)
            args=['lean']
            if build:
                out=Path(d)/(name+'.olean')
                out.parent.mkdir(exist_ok=True,parents=True)
                args+=['-o',str(out)]
            p=subprocess.run(args+[name+'.lean'],cwd=root,env=env,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
            print(p.stdout,flush=True)
            p.check_returncode()
            if 'sorryAx' in p.stdout or 'uses `sorry`' in p.stdout:
                raise RuntimeError('Incomplete proof')
            return p.stdout
        for mod in ['research/UK1/Foundation','research/UK1/Boundary']:
            lean(mod,True)
        for mod in ['First','Boundary']:
            lean('research/KB/'+mod)
        subprocess.run([sys.executable,'research/KB/cli.py'],cwd=root,check=True)
        rows={}
        for row in lean('research/KB/Bench').splitlines():
            if row.endswith(' us'):
                n,m,count,t=map(int,row.split()[:4])
                assert count==60*n
                rows.setdefault((n,m),[]).append(t)
        for n in [4,16,64,128]:
            assert all(len(rows[n,m])==5 for m in range(3))
            print('KB19 median ms',n,[statistics.median(rows[n,m])/1000 for m in range(3)])
        print('KB1-19 OK')
        lean('research/KB/Open')
        lean('research/KB/Api',True)
        for mod,tag,count in [('Demo','KB26',3),('Wide','KB23',12)]:
            times={}
            for line in lean('research/KB/'+mod).splitlines():
                if line.startswith(tag+' '):
                    fields=line.split()
                    times.setdefault(tuple(fields[1:-1]),[]).append(int(fields[-1]))
            assert len(times)==count
            for key,ts in sorted(times.items()):
                assert len(ts)==5
                print(tag,'median ms',*key,statistics.median(ts)/1000)
        print('KB20-26 OK')

if __name__=='__main__':
    if not __debug__:
        sys.exit('Assertions must be enabled')
    main()
