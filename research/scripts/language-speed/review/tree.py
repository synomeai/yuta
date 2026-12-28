from diff import bench,w,Path
p=Path('Tests/one_limits.py')
env={}
exec('TREE = '+p.read_text().split('\nTREE = ')[1].split('ACCEPTED.append')[0],env)
path=w/'40.yuta'
path.write_text(env['TREE'] % tuple((c+'(')*40+'x'+')'*40 for c in 'de'))
for root in ['../MN/','']:
    print(root,bench.measure(root+'.lake/build/bin/yuta',[str(path)],15,400000000))
