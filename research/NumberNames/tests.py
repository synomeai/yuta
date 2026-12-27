from run import *
base=work/'NN'
def native(src,name,main='one-parser',mode='NN'):
    d=work/mode
    out=work/(mode+name)
    env=dict(os.environ,LEAN_PATH=str(d/'.lake/build/lib/lean'))
    rsp=(d/'.lake/build/bin'/(main+'.rsp')).read_text().splitlines()[1:]
    # Paths in transferred Lake response files point to the original tree.
    rsp=[('"'+str(d)+'/.lake/build/'+s.split('/.lake/build/',1)[1]) if '/.lake/build/' in s else s for s in rsp]
    out.with_suffix('.rsp').write_text('\n'.join(rsp)+'\n')
    for args in [[bin/'lean','-c',str(out)+'.c',src],[bin/'leanc','-O1','-c',str(out)+'.c','-o',str(out)+'.o'],[bin/'clang',str(out)+'.o','@'+str(out)+'.rsp','-o',out]]:
        rc,o,e,t=run(args,env=env)
        if rc:raise RuntimeError((args,(o+e)[-1200:]))
    return out
if __name__=='__main__':
    lexer=native('Tests/OneLexer.lean','Lexer')
    for args in [[lexer],[base/'.lake/build/bin/round-trip',20000,*sorted(Path('Examples').rglob('*.yuta'))],*[[base/'.lake/build/bin/one-parser',p] for p in ['Descent','Machine']]]:
        print(args[:2],run(args),flush=True)
