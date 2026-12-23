"""B4.3c. Receiver-owned finite catalog. Proposals are constraints, never verdicts."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from b43_policy import EX, OPS, PUBLIC, load_policy, implementation, explore, certify

SLOTS = ("carrier", "impl", "start", "invariant", "bound", "proof")
DEFAULT = {name: EX/(name+".yuta") for name in ("Low", "High", "Recent")}


def states(source):
    # Only the nullary State enumeration used by this pilot. Check the same
    # snapshot through yuta; this recognizes neither arbitrary types nor APIs.
    items = re.findall(r"\binductive\s+State\s*\{([^{}]*)\}", source)
    if len(items) != 1 or not re.fullmatch(r"(?:\s*\w+\s*;)+\s*",items[0]):
        raise ValueError("unsupported State declaration")
    return re.findall(r"\w+",items[0])


def catalog(policy, files, work, limit=64):
    rows, unknown, rejected = [], [], []
    for name,path in files.items():
        try:
            step = implementation(path,work)
            domain = states((work/"Candidate.yuta").read_text())
            for start in domain:
                key = dict(impl=name, start=start, carrier=domain)
                outcome = explore(policy,step,start,limit)
                if outcome["status"] == "unknown":
                    unknown.append({**key, **outcome})
                    continue
                if outcome["status"] == "counterexample":
                    rejected.append({**key, **outcome})
                    continue
                pairs = outcome["pairs"]
                support = sorted({c for _,c in pairs})
                if not set(support) <= set(domain):
                    raise ValueError("successor outside state type")
                # Include every supported concrete transition, not just the
                # public projection. Used only as a replayable candidate.
                proof = [[c,a,*step(c,a)] for c in support for a in OPS]
                rows.append({**key, "invariant":support, "bound":[list(x) for x in pairs],
                             "proof":proof})
        except (OSError,ValueError,subprocess.TimeoutExpired) as err:
            unknown.append(dict(impl=name,reason=str(err)))
    return dict(rows=rows,unknown=unknown,rejected=rejected,providers=list(files))


def validate(q):
    if not isinstance(q,dict) or not set(q)<=set(SLOTS):
        raise ValueError("only proposal slots may be supplied")
    for k,v in q.items():
        if k in ("impl","start"):
            if not isinstance(v,str):
                raise ValueError(k)
        elif k in ("carrier","invariant"):
            if not isinstance(v,list) or not all(isinstance(x,str) for x in v) or len(v)!=len(set(v)):
                raise ValueError(k)
        else:
            if not isinstance(v,list) or not all(isinstance(t,list) and len(t)==
                    (2 if k=="bound" else 4) and all(isinstance(x,str) for x in t) for t in v):
                raise ValueError(k)
            if len(v)!=len(set(map(tuple,v))):
                raise ValueError("duplicate "+k)


def conflict(row,q):
    for k in ("impl","carrier","start"):
        if k in q and k in row and q[k]!=row[k]:
            return k
    if "invariant" in q:
        allowed = set(q["invariant"])
        if (not allowed <= set(row["carrier"]) or
                not set(row["invariant"]) <= allowed):
            return "invariant"
    if "bound" in q:
        allowed = set(map(tuple,q["bound"]))
        if (any(s not in PUBLIC or c not in row["carrier"] for s,c in allowed)
                or not set(map(tuple,row["bound"])) <= allowed):
            return "bound"
    if "proof" in q and sorted(q["proof"])!=sorted(row["proof"]):
        return "proof"
    return None


def residual(db,q):
    validate(q)
    rows, mismatches = [], []
    for row in db["rows"]:
        k = conflict(row,q)
        if k:
            mismatches.append(dict(impl=row["impl"],start=row["start"],slot=k))
        else:
            rows.append(row)
    # Even if the remaining known rows agree, unresolved providers must not
    # silently disappear. Unknown rows can only be excluded by known keys.
    keys = {k:q[k] for k in ("impl","carrier","start") if k in q}
    unknown = [r for r in db["unknown"] if not conflict(r,keys)]
    rejected = [r for r in db["rejected"] if not conflict(r,keys)]
    if "impl" in q and q["impl"] not in db["providers"]:
        unknown.append(dict(impl=q["impl"],reason="provider not loaded"))
    status = "unknown" if unknown else "pending" if rows else "no-match-in-catalog"
    return dict(status=status,unassigned=[k for k in SLOTS if k not in q],
                select=[k for k in ("impl","start") if k not in q],
                supplied=q,
                rows=rows,unknown=unknown,rejected=rejected,conflicts=mismatches)


def close(policy,files,q,work):
    # Never trust a previous catalog or a client-reported success. Bind the
    # selected provider and start again, deriving omitted witnesses locally.
    validate(q)
    if "impl" not in q or "start" not in q:
        return residual(catalog(policy,files,work),q)
    name = q["impl"]
    if name not in files:
        return dict(status="unknown",reason="provider not loaded")
    db = catalog(policy,{name:files[name]},work)
    result = residual(db,q)
    if result["status"]!="pending":
        return result
    row, = result["rows"]
    table = {(c,a):(o,d) for c,a,o,d in row["proof"]}
    certify(policy,lambda c,a:table[c,a],row["start"],list(map(tuple,row["bound"])),work)
    return dict(status="certified-table",selection=row,
                supplied=q,derived=result["unassigned"])


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("proposal",type=Path,help="JSON partial assignment; {} for all rows")
    parser.add_argument("--close",action="store_true")
    parser.add_argument("--candidate",type=Path,help="add a local implementation as Candidate")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        try:
            work = Path(tmp)
            q = json.loads(args.proposal.read_text())
            files = dict(DEFAULT)
            if args.candidate:
                files["Candidate"] = args.candidate
            policy = load_policy(work)
            result = (close(policy,files,q,work) if args.close else
                      residual(catalog(policy,files,work),q))
        except (ValueError,OSError,subprocess.TimeoutExpired) as err:
            result = dict(status="unknown",reason=str(err))
        print(json.dumps(result,ensure_ascii=False))
        raise SystemExit({"certified-table":0,"no-match-in-catalog":1}.get(result["status"],3))
