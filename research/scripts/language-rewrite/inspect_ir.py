from common import *
for name in ['Motive','Move']:
    rc,o,e,t=run([bin/'lean','--run',here.parents[1]/('LanguageRewrite'+name+'.lean')],env=dict(os.environ,LEAN_PATH=str(work/'IR/.lake/build/lib/lean')))
    print(name,rc,o,e,flush=True)
    if rc:sys.exit(rc)
