from diff import pair, w, os
# Feed exactly the same input on both launches, even with reversed order.
import bench
measure=bench.measure
def rewind(*args):
    os.lseek(0,0,os.SEEK_SET)
    return measure(*args)
bench.measure=rewind
p=w/'batch.yuta'
for n in [10,12,32,96]:
    p.write_text('Library L { data T { Z; P(T,T); } fn f(x:T):T { '+'P('*n+'x'+',Z)'*n+' } }\n')
    for count in ([128,1024,4096] if n==32 else [512]):
        data=w/'input'
        data.write_text('Z\nP(Z,Z)\n'*(count//2))
        with data.open() as inp:
            os.dup2(inp.fileno(),0)
            for i in range(5):
                code,out=pair(f'batch{n}x{count}',['run',str(p),'--','f','-'],i)
                assert code==0 and len(out.splitlines())==count
