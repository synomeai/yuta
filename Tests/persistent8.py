"""Fresh receiver on each call. No yuta7, build tree or generator at runtime."""
from pathlib import Path
from shutil import copy2, copytree
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def test(d):
    def call(*args, error=None):
        p = run(list(map(str, args)), cwd=d, text=True, capture_output=True, timeout=30)
        if error is not None:
            assert p.returncode != 0 and error in p.stderr, (args,p)
        else:
            assert p.returncode == 0, (args,p)
        return p.stdout

    old, new = [copy2(ROOT/".lake/build/bin"/name,d/name) for name in ("yuta6","yuta8")]
    client = copy2(ROOT/"Examples/A8/client.py", d/"client.py")
    src = copytree(ROOT/"Examples/A6",d/"sender")
    call(old,"pack",src,"a")
    for name in ("Write.yuta","Guarantees.yuta"):
        copy2(ROOT/"Examples/A7/Generated"/name,src/name)
    call(old,"pack",src,"b")
    assert (d/"a/Write.yuta").read_bytes() != (d/"b/Write.yuta").read_bytes()
    src.rename(d/"offline")
    path = d/"data"
    pending = d/"data.a8-pending"
    call(old,"init",path,1,7,2,12,37)
    assert call(executable,client,old,"a",path,1,7,2,12,37,45).splitlines() == [
        "denied spare=45 store-v1 1 7 2 12 37","granted spare=12 store-v1 1 7 3 45 37"]
    oldBytes = path.read_bytes()
    assert oldBytes == b"store-v1 1 7 3 45 37\n"
    def migrate(*ticket, pkg="b", error=None):
        result = call(new,"migrate",pkg,path,*ticket,error=error)
        if error:
            assert path.read_bytes() == oldBytes
        return result

    # A weak proof and an implementation violating Denied cannot replace this package.
    bad = copytree(d/"b",d/"bad")
    copy2(ROOT/"Examples/A7/Generated/Counterexample.yuta",bad/"Write.yuta")
    migrate(1,7,3,pkg="bad",error="mismatch")
    for t in [(0,7,3),(1,0,3),(1,7,2)]:
        migrate(*t,error="wrong world")
    oldstage = d/"data.pending"
    oldstage.write_text("partial")
    migrate(1,7,3,error="legacy pending")
    assert oldstage.read_text() == "partial"
    oldstage.unlink()
    pending.write_bytes(b"partial migration")
    migrate(1,7,3,error="pending write")
    call(new,"abort-migration",path,1,7,2,error="wrong world")
    assert pending.exists()
    call(new,"abort-migration",path,1,7,3)
    assert not pending.exists() and path.read_bytes() == oldBytes
    assert migrate(1,7,3) == "migrated store-v1 1 7 3 45 37\n"
    assert path.read_text() == "store-v2 1 7 3 9517 -\n"
    assert call(new,"read",path,1,7,3).encode() == oldBytes
    call(new,"recover",path,1,7,2,45,error="unknown outcome")
    call(old,"run","a",path,1,7,3,"grant",99,error="invalid store")
    call(new,"migrate","b",path,1,7,3,error="invalid store")
    # Identical client and expectations despite the new on-disk representation.
    assert call(executable,client,new,"b",path,1,7,3,45,37,83).splitlines() == [
        "denied spare=83 store-v1 1 7 3 45 37","granted spare=45 store-v1 1 7 4 83 37"]
    saved = path.read_bytes()
    for t in [(1,7,3),(1,8,4),(0,7,4)]:
        call(new,"run","b",path,*t,"grant",20,error="wrong world")
    call(new,"run","bad",path,1,7,4,"grant",20,error="mismatch")
    assert path.read_bytes() == saved

    # Stop immediately before publication. Never replay the temporary file.
    assert call(new,"run","b",path,1,7,4,"stage",37) == "staged; not committed\n"
    assert pending.exists() and path.read_bytes() == saved
    call(new,"run","b",path,1,7,4,"grant",37,error="pending write")
    call(new,"recover",path,1,7,2,37,error="unknown outcome")
    assert pending.exists()
    assert call(new,"recover",path,1,7,4,37) == "uncommitted retry=37\n"
    assert not pending.exists() and path.read_bytes() == saved
    # Drop the grant response; recover using only the original request.
    call(new,"run","b",path,1,7,4,"grant",37)
    committed = path.read_bytes()
    for _ in range(2):
        assert call(new,"recover",path,1,7,4,37) == "committed previous=83 generation=5\n"
    call(new,"run","b",path,1,7,4,"grant",37,error="wrong world")
    call(new,"recover",path,1,7,4,38,error="unknown outcome")
    call(new,"recover",path,2,7,4,37,error="unknown outcome")
    assert path.read_bytes() == committed
    # Same byte on both sides and same request value still rotates generation.
    call(new,"run","a",path,1,7,5,"grant",37)
    call(new,"recover",path,1,7,4,37,error="unknown outcome")
    assert call(new,"recover",path,1,7,5,37) == "committed previous=37 generation=6\n"

    for data, reason in [
        ("store-v2 1 7 4 65536 -\n","word out of range"),
        ("store-v2 1 7 4 0 256\n","byte out of range"),
        ("store-v2 1 7 0 0 23\n","invalid previous"),
        ("store-v2 1 7 4 00 -\n","noncanonical"),
        ("store-v2 1 7 4","expected store-v2")]:
        path.write_text(data)
        call(new,"run","b",path,1,7,4,"grant",1,error=reason)
        assert path.read_text() == data
    for left,right in [(255,255),(255,0),(0,255),(0,0)]:
        bound = d/f"bounds-{left}-{right}"
        call(old,"init",bound,0,0,0,left,right)
        call(new,"migrate","b",bound,0,0,0)
        assert call(new,"read",bound,0,0,0) == f"store-v1 0 0 0 {left} {right}\n"
    print("A8: client, migration, incompatible exchange, interruption, lost reply, stale tickets and bounds OK")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        test(Path(tmp))
