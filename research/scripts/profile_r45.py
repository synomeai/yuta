"""Run after lake build r4bench. Instrument temporary copies of Lean 4.37.1 C.
No edits to the Lean checker, Lake object files or the baseline executable.
"""
import csv
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile

IR = Path('.lake/build/ir').resolve()
BIN = IR.parent / 'bin'
MODULES = ['research/R4Bench', 'Candidate/Check', 'Candidate/ConvertCheck',
           'Candidate/Elaborate', 'Candidate/Evidence', 'Candidate/Projection',
           'Yuta/Kernel/Binding', 'Yuta/Kernel/Expr']
# Match at _start to include tail recursion compiled as goto.
NODES = {
    'slots': '_Checker_entry', 'rename': '_Expr_rename', 'subst': '_Expr_subst',
    'eq': '_instDecidableEqExpr_decEq', 'raw': '_Checker_raw',
    'position': '_Conversion_position', 'perm': '_Checker_close_spec__2_spec__2',
}
# Only outer call sites. The timer measures whole calls, including their children.
COST = {
    'lookup': '_Checker_entry', 'projectVar': '_variableOut',
    'applySubst': '_Expr_instantiate', 'append': 'l_List_appendTR___redArg',
    'close': '_close___redArg', 'allowed': '_Checker_allowed',
    'compare': '_instDecidableEqExpr_decEq', 'fit': '_Check_fit',
    'toRaw': '_Checker_raw',
    # Subset of close, never add to the inclusive close time.
    'permCheck': 'List_isPermTR___at___00Yuta_Pilot_Checker_close_spec__2',
}
COUNTS = [*NODES, 'beta', 'appendItems', 'closeItems', 'fitCalls', 'eqCalls', 'applyCalls']
TIMES = [*COST, 'total']

def inject(module, timed):
    source = (IR / (module + '.c')).read_text()
    names = TIMES if timed else COUNTS
    fields = ','.join('r45_' + key for key in names)
    code = ['extern int printf(const char *, ...);', 'extern unsigned long long uv_hrtime(void);',
            ('extern ' if module != 'research/R4Bench' else '') + 'unsigned long long ' + fields + ';']
    fn = ''
    for line in source.splitlines():
        decl = re.match(r'LEAN_EXPORT \S+ (\w+)\(.*\)\{', line)
        if decl:
            fn = decl[1]
        call = re.fullmatch(r'\w+ = (\w+)\((.*)\);', line)
        if not timed and line == '_start:':
            # Lean emits an opening block immediately after this label.
            code.append(line)
            for key, suffix in NODES.items():
                if fn.endswith(suffix):
                    code.append(f'++r45_{key};')
            continue
        if not call:
            code.append(line)
            continue
        callee, args = call.groups()
        if callee.endswith('_Bench_run') and fn.endswith('_Bench_timed'):
            code.append(fields.replace(',', ' = ') + ' = 0;')
            if timed:
                code.append('unsigned long long start = uv_hrtime();')
            code.append(line)
            if timed:
                code.append('r45_total = uv_hrtime() - start;')
            code.append('printf("R45,' + ','.join(['%llu']*len(names)) + '\\n",' + fields + ');')
            continue
        if not timed and module == 'Candidate/Evidence' and callee.endswith('_Expr_instantiate'):
            code.append('++r45_beta;')
        key = next((k for k, suffix in COST.items() if callee.endswith(suffix)), None)
        if not timed and 'List_filterTR_loop' in callee and fn.endswith('_close___redArg'):
            var = args.split(',')[0]
            code.append(f'for (lean_object *p={var}; lean_obj_tag(p); p=lean_ctor_get(p,1)) ++r45_closeItems;')
        if not timed and key == 'compare' and module in ('Candidate/Check', 'Candidate/ConvertCheck', 'Candidate/Elaborate'):
            code.append('++r45_eqCalls;')
        # Skip recursive calls, wrappers and unrelated primitive implementations.
        if (module not in ('Candidate/Check', 'Candidate/ConvertCheck', 'Candidate/Elaborate')
                or not key or fn == callee or fn.endswith('___boxed')
                or (key == 'fit' and '_transfer___redArg' not in fn)
                or (key == 'compare' and module == 'Candidate/ConvertCheck')
                or (key == 'lookup' and '_infer___redArg' not in fn)
                or (key == 'close' and not fn.endswith(('_infer___redArg', '_build___redArg')))):
            code.append(line)
            continue
        if timed:
            code.extend(['{ unsigned long long stamp = uv_hrtime();', line,
                         f'r45_{key} += uv_hrtime() - stamp; }}'])
        else:
            if key == 'append':
                var = args.split(',')[0]
                code.append(f'for (lean_object *p={var}; lean_obj_tag(p); p=lean_ctor_get(p,1)) ++r45_appendItems;')
            if key == 'fit':
                code.append('++r45_fitCalls;')
            if key == 'applySubst':
                code.append('++r45_applyCalls;')
            code.append(line)
    return '\n'.join(code) + '\n'


def build(tmp, timed):
    prefix = Path(subprocess.check_output(['lake','env','lean','--print-prefix'], text=True).strip())
    clang = prefix / 'bin' / 'clang'
    flags = ['-O3', '-DNDEBUG', '-DLEAN_EXPORTING', '-I', prefix/'include',
             '--sysroot', prefix, '-nostdinc', '-isystem', prefix/'include/clang',
             '-ffunction-sections', '-fdata-sections', '-fvisibility=hidden', '-ffp-contract=off']
    rsp = (BIN/'r4bench.rsp').read_text()
    for module in MODULES:
        src = tmp / (module.split('/')[-1] + '.c')
        obj = src.with_suffix('.o')
        src.write_text(inject(module,timed))
        subprocess.run([clang, *flags, '-c',src,'-o',obj], check=True)
        old = str(IR / (module + '.c.o.export'))
        assert rsp.count(old) == 1, old
        rsp = rsp.replace(old, str(obj))
    (tmp/'link.rsp').write_text(rsp)
    exe = tmp/'profile'
    subprocess.run([clang, '-o',exe,'@'+str(tmp/'link.rsp')], check=True)
    return exe


def run(exe, key, timed):
    engine, kind, n = key
    reps = 7 if timed else 1
    lines = subprocess.check_output([exe,engine,kind,str(n),str(reps)], text=True).splitlines()
    assert lines[-1].split(',')[:3] == [engine,kind,str(n)] and len(lines) == reps+1
    samples = [[int(x) for x in row.split(',')[1:]] for row in lines[:-1]]
    names = TIMES if timed else COUNTS
    return dict(zip(names, map(statistics.median, zip(*samples)), strict=True))


def validate(data):
    # Independent formulas for these closed workloads. Detect changes in
    # generated names, missing instrumentation and accidental double counts.
    for (engine, kind, n), r in data.items():
        assert r['slots'] == r['position'] > 0 and r['eq'] >= r['eqCalls'] > 0
        assert r['applyCalls'] > 0 and r['raw'] > 0
        assert all(r[k] > 0 for k in ('lookup','projectVar','close','allowed','applySubst','append'))
        if engine == 'conv':
            assert r['fitCalls'] == r['applyCalls'] and r['fit'] > 0
        if kind in ('linear','reverse'):
            pairs = n*(n+1)//2
            assert r['slots'] == r['closeItems'] == pairs+n+1
            assert r['rename'] == pairs+(n+1)*(2*n+1)
            assert r['appendItems'] == pairs and r['subst'] == n*n
            assert r['perm'] == (pairs+2*n+1 if kind == 'linear' else (n+1)**2)
            assert 0 < r['permCheck'] < r['close'] and r['beta'] == 0
        if kind == 'batch':
            assert r['rename'] == n+1 and r['subst'] == n
        if kind in ('wideDiff','diff'):
            depth = n+1 if kind == 'wideDiff' else 8
            base = data[engine,kind.replace('Diff','Same').replace('diff','same'),n]
            assert r['rename'] == base['rename']
            extra = 2*n*depth if engine == 'conv' else 0
            assert r['beta'] == 3*depth+extra == base['beta']+extra
            assert r['subst'] == base['subst']+extra


def main():
    jobs = [(e,k,n) for k in ('linear','reverse','batch','wideSame','wideDiff','same','diff')
            for n in ((64,128,256) if k.startswith('wide') else (256,512,1024))
            for e in ('exact','elab','conv') if e != 'exact' or k not in ('diff','wideDiff')]
    data = {key:{} for key in jobs}
    with tempfile.TemporaryDirectory() as d:
        for timed in (False,True):
            exe = build(Path(d),timed)
            for key in jobs:
                data[key].update(run(exe,key,timed))
    validate(data)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['engine','case','n',*COUNTS,*(k+'_ns' for k in TIMES)])
    for key,row in data.items():
        writer.writerow([*key,*row.values()])

if __name__ == '__main__':
    main()
