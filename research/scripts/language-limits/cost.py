from run import *
def source(n,fixed=True,end='refl'):
    typ='W(Z)' if fixed else 'W(a)'
    args=','.join(f'w{j}:{typ}' for j in range(n))
    return ('Library M { data N { Z; } data W(i:N) { K(index n:N):W(n); } fn f(a:N,'+
        args+'):N { '+''.join(f'match w{j} {{ K(_) => ' for j in range(n))+end+'; }'*n+' } }')
if __name__=='__main__':
    for n in [6,8,10,12,14,16]:
        for fixed,end in [(False,'refl'),(True,'Z'),(True,'refl')]:
            r=brief(invoke('L4',['/dev/stdin'],8,512,source(n,fixed,end)))
            print(n,fixed,end,r[0],r[2],r[3],r[1][:88],flush=True)
