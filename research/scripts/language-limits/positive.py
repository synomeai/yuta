"""Cost of inferring necessary equations, with a well-typed innermost body."""
from cost import *
def good(n):
    s=source(n,True,'BODY')
    for i in range(n):
        s=s.replace('K(_)',f'K(k{i})',1)
    return s.replace('BODY','{ '+''.join(f'let r{i}:W(Z) = K(k{i}); ' for i in range(n))+'Z }')
if __name__=='__main__':
    for n in (1,4,6,8,10,12,14):
        r=brief(invoke('L4',['/dev/stdin'],6,512,good(n)))
        print(n,r[0],r[2],r[1][:110],flush=True)
