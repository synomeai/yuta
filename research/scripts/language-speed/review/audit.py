"""Run through turn.py, from SHR. Use existing oleans without writing to MN."""
from diff import bench,w,Path,os
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean'
here=Path(__file__).parent
def run(root,path):
    os.environ['LEAN_PATH']=str((Path(root)/'.lake/build/lib/lean').resolve())
    code,_,_,_,out,err=bench.measure(str(lean),['-j2',str(path)],120,2200000000)
    print(out,err)
    assert code==0
    return out
assert run('../MN',here.parents[2]/'LanguageSpeedReviewAudit.lean')==run('.',here.parents[2]/'LanguageSpeedReviewAudit.lean')
p=w/'SharingAudit.lean'
p.write_text('import Yuta.Kernel.Parameters.Decide\n'+''.join(
    '#print axioms UK2.Shared.'+n+'_eq\n' for n in
    'eval run normal equal vars shift liftFast substFast choose comparison nf same'.split()))
run('.',p)
run('.','Tests/Sharing.lean')
run('.',here.parents[2]/'LanguageSpeedReviewDepth.lean')
