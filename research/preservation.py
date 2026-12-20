"""M0.35e: test proposed changes outside the trusted kernel after lake build."""
from compare import base, edit, run_variants


def local(src, guard):
    old = '''    let r ← infer fuel ((b,a)::c) p body
    let used ← r.unbind b'''
    new = '''    let switch := p != .run && b.phase == .exist && b.usage == .linear
    let r ← infer fuel ((b,a)::c) (if switch then .run else p) body
    let used ← r.unbind b'''
    if guard:
        new += '\n    if switch && !used.isEmpty then throw .capture'
    return edit(src, old, new)


def retry(src):
    # Probe the whole lambda body, including local binders from unpack.
    # Only retry the specific refusal. Never turn exhaustion into success.
    return edit(src, '    let r ← infer fuel ((b,a)::c) p body', """
    let r ← match infer fuel ((b,a)::c) p body with
      | .error .linearAccess => do
        if p == .run || b.phase != .exist then throw .linearAccess
        let alt ← infer fuel ((b,a)::c) .run body
        if !(← alt.unbind b).isEmpty then throw .capture
        pure alt
      | other => other""")


def narrow(src):
    return edit(src, 'if p != .run || !eligible', 'if p == .index || !eligible')


variants = {
    'Base': base,
    'Local': local(base, True),
    'ProofCalls': narrow(base),
    'Both': narrow(local(base, True)),
    'Retry': narrow(retry(base)),
    'Unguarded': narrow(local(base, False)),
}


def tests(name):
    move = name in ('Local', 'Both', 'Retry', 'Unguarded')
    calls = name in ('ProofCalls', 'Both', 'Retry', 'Unguarded')
    leak = 'ok' if name == 'Unguarded' else 'capture' if move else 'linearAccess'
    checks = [
        ('check .run source many', 'ok'),
        ('check .run target many', 'ok' if move else 'linearAccess'),
        ('check .run composedSource many', 'ok'),
        ('check .run composedTarget many', 'ok' if name == 'Retry' else 'linearAccess'),
        ('check .run captured ann', 'ok'),
        ('check .run opened ann', 'ok' if calls else 'mismatch'),
        ('check .run hiddenOp (arr lin operation hiddenTy)', leak),
        ('check .run beforeRaw callerTy', 'linearAccess'),
        ('check .run afterRaw callerTy', 'linearAccess'),
        ('check .run viaLemma (copyTy propositions token token)', 'capture'),
        ('check .run (app callTwice (limit ident)) many', 'mismatch'),
        ('check .index ident once', 'mismatch'),
    ]
    print(name, len(checks), 'checks', flush=True)
    src = 'open Tests.Preservation Tests.Contracts Tests.Architecture Tests.Sigma\n'
    for term, want in checks:
        pattern = '.ok _' if want == 'ok' else '.error .' + want
        src += f'#guard ({term} matches {pattern})\n'
    return src


if __name__ == '__main__':
    run_variants('Tests.Preservation', variants, tests)
