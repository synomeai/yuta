"""Run controlled variants of the M0 checker without changing the kernel.
Run lake build first. No proof for the original checker applies to a variant.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
source = (root / 'Yuta/Kernel/Check.lean').read_text()
start = source.index('inductive Error')
base = source[start:source.index('end Yuta.Check', start)]


def edit(s, before, after):
    if s.count(before) != 1:
        raise ValueError(f'Review changed checker before repeating experiment: {before}')
    return s.replace(before, after)


before = edit(base, 'b.usage == .unrestricted && u != .prop⟩', 'b.usage == .unrestricted⟩')
# Negative control: hide demand only at the first erased field.
# Keep the original demand in the result and check the provider normally.
unsafe = edit(base, 'transfer fuel c b x rx.uses\n    let ty',
              'transfer fuel c b x (if b.phase == .erase then [] else rx.uses)\n    let ty')

def observe(condition):
    return edit(base, '  if b.usage == .linear &&\n      (p == .index',
                f'  if p == .index && ({condition}) then return ⟨rename (fun j => j+i+1) a, []⟩\n'
                '  if b.usage == .linear &&\n      (p == .index')


cases = {
    "Current": base,
    "BeforeFacts": before,
    "Unsafe": unsafe,
    "ObserveAny": observe("true"),
    "ObserveNat": observe('a == .const "Nat"'),
}

# A result of depthLimit, unbound, etc. must never count as a deliberate refusal.
def tests(name):
    fact = name != "BeforeFacts"
    nat = name in ("ObserveNat", "ObserveAny")
    lib = 'open Tests.Sigma Tests.Architecture Tests.Axes\n'
    checks = [
        ('check .proof twice twiceTy', 'ok' if fact else 'reuse'),
        ('check .run discardFact discardTy', 'ok' if fact else 'reuse'),
        ('check .run (copyTerm propositions ghost token) (copyTy propositions ghost token)',
         'ok' if fact else 'reuse'),
        ('check .run (copyTerm smallU ghost token) (copyTy smallU ghost token)', 'reuse'),
        ('check .run (copyTerm smallU token token) (copyTy smallU token token)', 'usage'),
        ('check .run (copyTerm propositions token token) (copyTy propositions token token)', 'usage'),
        ('check .run viaLemma (copyTy propositions token token)', 'capture' if fact else 'reuse'),
        ('check .run (smuggle propositions) (smuggleTy propositions)',
         'ok' if name == 'Unsafe' else 'capture' if fact else 'reuse'),
        ('check .run (smuggle smallU) (smuggleTy smallU)', 'reuse'),
        ('check .run (repack live token) (repackTy live token)', 'ok'),
        ('formation (dependent lin)', 'ok' if nat else 'linearAccess'),
        ('formation snapshotOnly', 'ok' if nat else 'linearAccess'),
        ('formation computedOnly', 'ok' if name == 'ObserveAny' else 'linearAccess'),
        ('check .run processValue processTy', 'ok'),
        ('check .run beforeRaw callerTy', 'ok' if nat else 'linearAccess'),
        ('check .run afterRaw callerTy', 'ok' if name == 'ObserveAny' else 'linearAccess'),
        ('formation (specialize propositions)', 'phase'),
        ('formation (instantiate endo propositions)', 'phase'),
    ]
    print(name, len(checks), "checks", flush=True)
    for term, want in checks:
        pattern = '.ok _' if want == 'ok' else '.error .' + want
        lib += f'#guard ({term} matches {pattern})\n'
    return lib


def run_variants(module, variants, make_tests):
    parts = [f'import {module}']
    for name, src in variants.items():
        parts.extend([f'namespace Yuta.Probe{name}', 'open Expr', 'open Check (Position)',
                      src, make_tests(name), f'end Yuta.Probe{name}'])
    with TemporaryDirectory() as temp:
        path = Path(temp) / 'Variants.lean'
        path.write_text('\n'.join(parts))
        run(['lake', 'env', 'lean', str(path)], cwd=root, check=True)
    print('All isolated variants matched their expected successes and error categories.')


if __name__ == '__main__':
    run_variants('Tests.Architecture', cases, tests)
