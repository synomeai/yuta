"""Compare actual command-line results on the two representation boundaries."""
from pathlib import Path
import subprocess
import tempfile

HOST = Path(__file__).resolve().parent
BIN = HOST.parents[1] / ".lake/build/bin"


def test(source, output, name, args, expected, rejection=None):
    run = subprocess.run([BIN / "yuta", "run", source, "--", name, *args],
                         text=True, capture_output=True, check=True)
    answer = run.stdout.strip()
    if answer != str(expected):
        raise RuntimeError((source, answer, expected))
    out = subprocess.run([BIN / "yuta-wasm", output, source, "--", name],
                         text=True, capture_output=True)
    if rejection:
        if out.returncode != 1 or out.stderr.strip() != rejection or any(
                output.with_suffix(ext).exists() for ext in [".wasm", ".json"]):
            raise RuntimeError((source, out))
    else:
        out.check_returncode()
        js = """import {open} from './open.mjs';
const [base, name, ...args] = process.argv.slice(1);
console.log(BigInt.asUintN(64, open(base).call(name, ...args.map(BigInt))[0]).toString());"""
        got = subprocess.run(["node", "--input-type=module", "-e", js, output, name, *args],
                             cwd=HOST, text=True, capture_output=True, check=True).stdout.strip()
        if answer != got:
            raise RuntimeError((source, answer, got))
    print(f"{source.name} {name} {answer} / {rejection or got}")


with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    wide = HOST / "Wide.yuta"
    test(wide, tmp / "wide", "Wide.up", ["Box(0)"], 2**64, "number does not fit in a 64-bit word")
    top = tmp / "Top.yuta"
    top.write_text(wide.read_text().split("  data Big")[0] +
                   "  fn top: U64 { 18446744073709551615 }\n}\n")
    test(top, tmp / "top", "Wide.top", [], 2**64 - 1)
