"""B4.3c. Independent oracle for the finite search; typed cases use real yuta files."""
from itertools import permutations, product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research" / "scripts"))
from open_policy import SLOTS, DEFAULT, load_policy, catalog, residual, close


def keys(rows):
    return {(r["impl"],r["start"]) for r in rows}


def main(tmp):
    policy = load_policy(tmp)
    files = dict(DEFAULT)
    db = catalog(policy,files,tmp)
    valid = {("Low","S3"),("High","S0"),("Recent","Prefer0"),("Recent","Prefer1")}
    assert keys(db["rows"])==valid and len(db["rejected"])==9 and not db["unknown"]
    low = next(r for r in db["rows"] if r["impl"]=="Low")
    both = residual(db,{"carrier":low["carrier"]})
    assert keys(both["rows"])=={("Low","S3"),("High","S0")}
    assert not residual(db,{"impl":"High","start":"S3"})["rows"]
    assert len(residual(db,{"impl":"Recent"})["rows"])==2
    assert residual(db,{"impl":"Outside"})["status"]=="unknown"
    # Both starts use the same transition proof. The proof by itself does not select a start.
    recent = next(r for r in db["rows"] if r["impl"]=="Recent")
    assert len(residual(db,{"proof":recent["proof"]})["rows"])==2

    # Incremental restriction against a fresh pass for every prefix.
    prefixes = 0
    for selected in db["rows"]:
        for order in permutations(SLOTS):
            q = {}
            rows = db["rows"]
            for k in order:
                q[k] = selected[k]
                rows = residual({**db,"rows":rows},{k:selected[k]})["rows"]
                fresh = residual(db,q)
                assert fresh["status"]=="pending" and rows==fresh["rows"]
                assert (selected["impl"],selected["start"]) in keys(rows)
                prefixes += 1
            assert rows==[selected]
    print("4 completions, 9 rejected starts, 2880 orders,",prefixes,"prefixes")

    # For 4 states enumerate every subset of the private domain and every
    # subset of the expected relation, with one extraneous pair allowed.
    claims = low["bound"]+[["Only1","S0"]]
    count = 0
    for mask,rmask in product(range(16),range(32)):
        q = dict(impl="Low",invariant=[c for i,c in enumerate(low["carrier"]) if mask>>i&1],
                 bound=[e for i,e in enumerate(claims) if rmask>>i&1])
        ok = bool(residual(db,q)["rows"])
        assert ok==(mask==15 and rmask in (15,31))
        count += ok
    assert count==2
    # Supersets are bounds, never certificates. Forging proof edges fails.
    assert not residual(db,{"impl":"Low","proof":low["proof"][:-1]})["rows"]
    assert not residual(db,{"impl":"Low","proof":low["proof"]+[["S0","Take","Got0","S1"]]})["rows"]
    for invalid in ({"policy":{}},{"proof":True},{"bound":[["Both"]]},
                    {"proof":[low["proof"][0]]*2}):
        try:
            residual(db,invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    mixed = catalog(policy,files,tmp,limit=4)
    partial = residual(mixed,{})
    assert partial["status"]=="unknown" and len(partial["rows"])==2
    assert residual(mixed,{"impl":"Low"})["status"]=="pending"
    assert residual(mixed,{"impl":"Recent"})["status"]=="unknown"
    print("512 invariant/bound pairs, 2 surviving; unknown and malformed evidence distinguished")

    q = {"impl":"Low","start":"S3"}
    first = close(policy,files,q,tmp)
    assert first["status"]=="certified-table" and first["selection"]==low
    # Reuse the same provider name and path. Never rely on either as evidence.
    path = tmp/"Edit.yuta"
    src = files["Low"].read_text()
    files["Low"] = path
    path.write_text(src+"\n")
    assert close(policy,files,low,tmp)["status"]=="certified-table"
    path.write_text(src.replace("Got0(S2)","Got1(S1)"))
    stale = close(policy,files,low,tmp)
    assert stale["status"]=="no-match-in-catalog" and stale["conflicts"][0]["slot"]=="proof"
    renewed = close(policy,files,{k:v for k,v in low.items() if k!="proof"},tmp)
    assert renewed["status"]=="certified-table"
    assert renewed["selection"]["proof"]!=low["proof"]
    path.write_text(src.replace("Got0(S2)","Got0(S3)"))
    bad = close(policy,files,q,tmp)
    assert bad["status"]=="no-match-in-catalog" and bad["rejected"][0]["prefix"]
    print("fresh replay: whitespace reused; policy-preserving edit needs new edges; stale state rejected")


if __name__=="__main__":
    with TemporaryDirectory() as work:
        main(Path(work))
