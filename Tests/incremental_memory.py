"""応答後の常駐量と、その時点までの最大常駐量をバイト単位で記録する。"""
import ctypes
import json
import os
import sys
from pathlib import Path
from incremental_bench import generated, request, resident, work


def current(pid):
    if sys.platform=="darwin":
        task = (ctypes.c_uint64*12)()
        lib = ctypes.CDLL("/usr/lib/libproc.dylib",use_errno=True)
        if lib.proc_pidinfo(pid,4,0,task,96)!=96:
            raise OSError(ctypes.get_errno())
        return task[1]
    return int(Path(f"/proc/{pid}/statm").read_text().split()[1])*os.sysconf("SC_PAGE_SIZE")


def measure(n):
    path = work/"resident.yuta"
    initial = generated(n,"independent","first")
    with resident([path]) as p:
        for i in range(201):
            # 5 回ごとに初版へ。エラー直後は直前の成功に戻す。
            j = 2 + (i//5*3 + min(i%5,2)) % (n-2)
            if j%10==8:
                j += 1
            old = f"fn f{j}(x: B): B {{ match x {{ A => Z; Z => A; }} }}"
            new = f"fn f{j}(x: B): B {{ {'K' if i%5==3 else 'x'} }}"
            src = initial.replace(old,new) if i%5 else initial
            assert not i%5 or src!=initial
            path.write_text(src)
            r = request(p)
            assert r["code"] == int(i%5==3) and r["rows"]<=8192, (i,r)
            print(json.dumps(dict(n=n,edit=i,current=current(p.pid),peak=r["rss"],
                                  rows=r["rows"],code=r["code"])),flush=True)
        print("quit",file=p.stdin,flush=True)
        assert p.wait()==0


if __name__=="__main__":
    for n in map(int,sys.argv[1:] or [100]):
        measure(n)
