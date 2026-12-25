"""Audit selected Lean declarations. Print the full index with --report."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
# Each group names a module and a namespace, which need not coincide.
GROUPS = """
CS01 research.ConstructionSpec ConstructionSpec underClient synthIff
CS09 research.Requirement Requirement exactCompletion typedButImpossible independent
CS17 research.CSZ.Intervention Intervention Swap.localToGlobal Machine.noOrigin
CS25 research.CSZ.Boundary Boundary least autonomousCut
CS33 research.CSZ.Protocol Protocol least evolving
CS41 research.CSZ.SemanticType SemanticType replace maximal
CS41 research.CSZ.SemanticType Recheck global
CS41 research.CSZ.Incremental Incremental exactLink sameRequest
T research.CSZ.Origins Origins largestDomain uniform
T research.CSZ.OriginGrades OriginGrades exactFits classify
U research.CSZ.UsageTrace UsageTrace exact erasePlug linear
U research.CSZ.UsageFlow UsageTrace optimal budgets
U research.CSZ.UsageJoint UsageTrace joint moduleJoint
U research.CSZ.UsageVM UsageTrace.VM evalBound
V research.CSZ.Obligation Obligation conserved noDouble settled noSubtract policies matrixLaw
V research.CSZ.ObligationVM Obligation transfer realized
W research.CSZ.Future Future fundamental
W research.CSZ.FuturePlan Future checked
W research.CSZ.FutureCases Future Tests.lostPermission Tests.ghostRun
X research.CSZ.Permission Permission copies arbitrary probes runtimeExact losesLogical allTags
X research.CSZ.PermissionVM Permission fundamental forget
X research.CSZ.PermissionCases Permission corrected admitted preparedRun route
Core YutaCheck.Check YutaCheck sound
B22 YutaRun.Guarantees YutaRun.Guarantees ready_iff checked_ready_iff
B22 YutaRun.Realization YutaRun.Realization fromCertificate
B22 YutaRun.Residual YutaRun.Residual conversion
B22 research.FrameReview FrameReview liveDestination
B23 YutaRun.Binary YutaRun.Binary construct select
Z1 research.CSZ.Z1 Z1 direct flipped demandEq views audits conserved contrast cannotRecover sixNeeded encoding actualPlans loadContrast
"""
BASE = {'propext', 'Classical.choice', 'Quot.sound'}


def audit():
    items = {}
    for row in GROUPS.strip().splitlines():
        group, module, namespace, *names = row.split()
        for name in names:
            key = namespace + '.' + name
            if key in items:
                raise ValueError(key)
            items[key] = group, module
    mods = sorted({module for _, module in items.values()})
    build = subprocess.run(['lake', 'build', *mods], cwd=ROOT, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if build.returncode:
        raise SystemExit(build.stdout)
    lines = ['import ' + mod for mod in mods]
    # Recheck the embedded B2.3a bridge against the same installed modules.
    page = (ROOT / 'docs/b23a.md').read_text()
    block, = re.findall(r'^```lean\n(.*?)^```', page, re.M | re.S)
    for line in block.splitlines():
        if line.startswith('import '):
            if line not in lines:
                raise SystemExit(f'Unbuilt import {line}')
        else:
            lines.append(line)
    for name in ['packetChecked', 'dispatchChecked', 'conserve']:
        items['BinaryReview.' + name] = 'B23', 'docs/b23a.md'
    for key in items:
        lines += [f'#check {key}', f'#print axioms {key}']
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Inventory.lean'
        path.write_text('\n'.join(lines) + '\n')
        check = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(path)],
                               cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check.returncode:
        raise SystemExit('\n'.join(s for s in check.stdout.splitlines() if 'error' in s) or check.stdout)
    rows = []
    remaining = check.stdout
    for key, (group, module) in items.items():
        marker = re.search("'" + re.escape(key) + "' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])", remaining)
        if not marker:
            raise SystemExit(f'No axiom report for {key}')
        deps = {s.strip() for s in (marker[1] or '').split(',') if s.strip()}
        if deps - BASE:
            raise SystemExit(f'{key}: review dependencies {sorted(deps - BASE)}')
        signature = remaining[:marker.start()].strip()
        if not signature.startswith(key):
            raise SystemExit(f'Unexpected #check output: {signature}')
        rows.append((group, module, key, signature, deps))
        remaining = remaining[marker.end():]
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--report', action='store_true')
    args = parser.parse_args()
    results = audit()
    if args.report:
        print('# Z1　代表定理の型と Lean 公理依存\n')
        print('対象は選定した宣言のみ。型に現れる数学的前提と、証明項が参照する Lean の公理は別に読む。\n')
        for group, module, key, signature, deps in results:
            source = module if module.endswith('.md') else module.replace('.', '/') + '.lean'
            print(f'## {group}　{key}\n\n{source}\n')
            print('~~~lean\n' + signature + '\n~~~\n')
            print('公理依存　' + (', '.join(sorted(deps)) or 'なし') + '\n')
    else:
        print('checked', len(results), 'declarations in', len({r[1] for r in results}), 'sources')
        print(Counter(dep for row in results for dep in row[4]))
