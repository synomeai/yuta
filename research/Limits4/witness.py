from run import *
d=D/'more'
for name in ['order-a','order-b','nested-index','as-equation','move']:
    for v in ['WB','MN','L4']:
        args=['exchange',d/'old.yuta','--',d/'version.yuta','--',d/'move.yuta'] if name=='move' else [d/(name+'.yuta')]
        r=brief(invoke(v,args,5,512))
        print(name,v,r[0],r[1].replace(str(d)+'/','')[:210],flush=True)
# A typed subject fixes the owner in the second reading.
with tempfile.TemporaryDirectory(dir=TMP) as td:
    m=Path(td)/'M.yuta'
    m.write_text((d/'move.yuta').read_text().replace('match S@2.Zero(I@2.X)', 'let q:D@2 = S@2.Zero(I@2.X); match q'))
    print('move typed',brief(invoke('MN',args[:-1]+[m],5,512)))
