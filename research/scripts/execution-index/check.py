"""From the repository root, after lake build yuta yuta-wasm."""
from pathlib import Path
import subprocess
import tempfile

here = Path("research/scripts/execution-index")
bin_dir = Path(".lake/build/bin")
word = "Examples/Word/Word.yuta"
files = [word, "Examples/Word/Bytes.yuta", "Tests/Host/Row.yuta", here/"Probe.yuta"]
names = """readAfter write back local later rows rowTest num numeric g ghostTest deep recTest polyTest keep ctor pair lawTest ptr mk eraseTest ghostPartial letGhost letErase plain capture via pairG pairE useFn useBytes useE measure rep""".split()

def run(*args):
    subprocess.run(args, check=True, timeout=60)

def expect(src, name, args, answer):
    got = subprocess.check_output([bin_dir/"yuta", "run", *src, "--", ("Cell." if src == cell else "Probe.") + name, *args],
                                  text=True, timeout=45).strip()
    assert got == answer, (name, got, answer)

names.extend("indirect makeMixed generics allModes single separate ghostLaw layout".split())
Path(".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=".work") as tmp:
    base = Path(tmp)/"probe"
    run(bin_dir/"yuta-wasm", base, *files, "--", *("Probe."+n for n in names))
    run("node", here/"check.mjs", base)
    cell = [word, here/"Cell.yuta"]
    expect(files, "rowTest", ["More(1,More(2,End))","7","0"], "More(1, More(2, More(7, End)))")
    for name, answer in [("readAfter","1"), ("write","(7, Full(254))"),
                         ("back","(7, Full(1))"), ("local","(7, Full(1))"),
                         ("lawTest","(7, Full(1))")]:
        expect(files, name, ["Full(1)","7"], answer)
    n = "S("*64 + "Z" + ")"*64
    expect(files, "measure", [n,"Full(1)","7"], "(7, Full(1))")
    expect(files, "recTest", [n,"Full(1)"], "Full(1)")
    exports = "after later catchIt test bench save".split()
    run(bin_dir/"yuta-wasm", base, *cell, "--", *("Cell."+f for f in exports))
    run("node", here/"cell.mjs", base)
    for name, x in [("after",1),("later",254)]:
        expect(cell, name, ["3","Push(1,0,Empty)"], f"Push({x}, 0, Empty)")
    run("lake", "env", "lean", "--run", "research/ExecutionIndexMeaning.lean")
