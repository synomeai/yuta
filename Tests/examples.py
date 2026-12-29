"""例の一組ごとに、意図した仮定だけが残ることを確かめる。"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "Examples"
BIN = ROOT / ".lake/build/bin/yuta"
seen = set()


def check(names, holes=""):
    paths = [HERE / (name + ".yuta") for name in names.split()]
    seen.update(paths)
    p = subprocess.run([BIN, *paths], capture_output=True, text=True, timeout=300)
    want = "checked" + (", open: " + holes if holes else "") + "\n"
    assert p.returncode == 0 and p.stdout == want, (names, want, p.stdout, p.stderr)


# 仮定を残す例の全件。穴が増えても減っても失敗する。
OPEN = {
    # 署名の正しさは外部の署名者に委ねる。
    "SignedCommand": "TrustedSigner.Signature, TrustedSigner.verify, TrustedSigner.signed, TrustedSigner.authorized, TrustedSigner.authentic, TrustedSigner.policy",
    # fill に与える仕様で、実装を添えていない。
    "Settings/Spec": "Settings.State, Settings.new, Settings.set, Settings.clear, Settings.get, Settings.save, Settings.restore, Settings.starts, Settings.sets, Settings.clears, Settings.save_keeps, Settings.never_saved, Settings.restores_saved, Settings.set_keeps_backup, Settings.clear_keeps_backup, Settings.backup_stays",
    # 配列の利用側を実装によらず検査する。Row と Log の証明は未完成。
    "Word/Word Array/Spec Array/Client": "Array.Array, Array.make, Array.free, Array.get, Array.set, Array.made, Array.found, Array.keeps, Array.other",
}
for names, holes in OPEN.items():
    check(names, holes)
for path in sorted(HERE.glob("*.yuta")) + sorted((HERE / "Data").glob("*.yuta")):
    if path not in seen:
        check(str(path.relative_to(HERE).with_suffix("")))
for folder, variants in {
    "Allocator": ["FirstFit Laws Client", "Last Laws Client"],
    "Bounded": ["Line History Client", "Halves History Client", "Rotation Proof History Client"],
    "Box": ["Twice Client"], "Codegen": ["Direct Proof"], "Lexer": ["Direct Proof"],
    "Format": ["Direct", "Rebuild"], "Frame": ["Direct", "Routed"],
    "Loans": ["Shelf Promises Client", "Slips Promises Client"],
    "Machine": ["Counter"], "Policy": ["High", "Low", "Recent"],
    "Queue": ["Chain Client", "Tagged Client"], "Sort": ["Direct Order"],
    "Notes": ["Protocol Safety Consequences Privacy Success Impl Proof Run"],
    "Parser": ["Grammar Action Sets Lookahead " + grammar + " " + part + " " + part + "Proof"
               for grammar in ("Brackets", "Yuta Syntax YutaSets YutaAction") for part in ("Descent", "Machine")],
}.items():
    for variant in variants:
        check(" ".join(folder + "/" + n for n in ["Spec", *variant.split()]))
word = "Word/Word Word/Bytes "
host = word + "Outside/System Outside/Tool Outside/World "
check(word + "Copy/Work Copy/Limits")
check(host + "Copy/Wanted Outside/Careful Copy/Copy Copy/Safe")
for tool in ("Grep", "Wc Count/Count Tool/Decimal"):
    check(host + "Tool/Talk Tool/Steps Tool/" + tool)
# Draft は書きかけ、Move は exchange 専用。配列の実装には証明がない。
other = {HERE / (n + ".yuta") for n in ("Format/Draft", "Queue/Move", "Array/Row", "Array/Log")}
assert set(HERE.rglob("*.yuta")) == seen | other, set(HERE.rglob("*.yuta")) - seen - other
