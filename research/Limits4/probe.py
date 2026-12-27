from build import *
fill=sys.argv[1:]==['fill']
os.environ['LEAN_PATH']=str((ROOT if fill else ROOT.parent/'MN')/'.lake/build/lib/lean')
r=brief(invoke('L4' if fill else 'MN',[D/('FillProbe.lean' if fill else 'GroundProbe.lean')],60,1536,exe=tool/'bin/lean'))
print(r[1])
sys.exit(r[0] or int('false' in r[1]))
