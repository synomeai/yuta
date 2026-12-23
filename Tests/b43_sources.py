"""B4.3d. No origin tag crosses the Lean receiver boundary."""
from itertools import permutations, product
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"Examples/B43D"
BIN = ROOT/".lake/build/bin/proposal-review"


def send(task, batch, fuel=12):
    data = "".join(json.dumps(q,separators=(",",":"))+"\n" for q in batch)
    p = subprocess.run([BIN,task,str(fuel)],text=True,input=data,
                       capture_output=True,timeout=90,check=True)
    rows = p.stdout.splitlines()
    assert len(rows)==len(batch) and not any("audit-" in r for r in rows), p.stdout[:300]
    return rows


def accepted(task, batch):
    results = send(task,batch)
    assert all(r.startswith(("accepted ","rejected ")) for r in results), set(results)
    return [(q,r) for q,r in zip(batch,results) if r.startswith("accepted ")]


def select(task, slots, names):
    # Search every bijection. No manual candidate or mapping is read here.
    options = [list(zip(slots,vs)) for vs in permutations(names)]
    good = accepted(task,options)
    print(task,len(options),"bijections,",len(good),"accepted")
    assert len(good)==1
    return dict(good[0][0])


def machine_policy():
    direct = select("policy",["start","post","State","advance","pre","inv"],
                    ["next","P","C","step","seed","base"])
    # Extend the accepted variable map by eta expansion and by a beta-redex.
    # The domain of the erased proof is instantiated from the first solution.
    variants = []
    for eta,redex in product((False,True),repeat=2):
        q = direct.copy()
        if eta:
            q["advance"] = ["lam","local",q["State"],["app",direct["advance"],"local"]]
        if redex:
            ty = ["app",q["inv"],["app",direct["advance"],q["start"]]]
            q["post"] = ["app",["lam","witness",ty,"witness"],q["post"]]
        variants.append(list(q.items()))
    results = send("policy",variants)
    assert all(r.startswith("accepted ") for r in results)
    assert results[0]==results[1] and results[2]==results[3] and results[0]!=results[2]
    # Only a proof computation changed in each equal pair. Eta-expanded code
    # has a different runtime representation; do not equate all accepted plans.
    return direct,variants[-1],results[-1]


def main():
    direct,generated,result = machine_policy()
    manual = json.loads((EX/"Policy.json").read_text())
    assert send("policy",[manual])[0]==result
    # Identical emitted code alone cannot establish equality in erased slots.
    different = [(k,"next" if k=="post" else v) for k,v in generated]
    assert send("policy",[different])==[result]
    assert send("policy",[["compare",manual,generated],["compare",manual,different]]) == [
        "same-images","different-images"]
    assert send("narrow",[[["shared","linear"]]])[0].endswith("fresh-ok")
    # Every order of a complete proposal, and every division of work on the
    # six slots. No answer is authorized by its producer or arrival order.
    assert set(send("policy",list(permutations(manual))))=={result}
    mixed = [[(k,v if take else dict(generated)[k]) for (k,v),take in zip(manual,mask)]
             for mask in product((False,True),repeat=len(manual))]
    assert set(send("policy",mixed))=={result}
    assert send("policy",[manual],0)==["unknown"]
    assert send("policy",[manual[:-1]])==["pending"]
    malformed = [manual+[manual[0]], manual+[["accepted","yes"]],
        manual+[["plan","skip"]], [["start","outside"]],
        [["start",["lam","seed","C","seed"]]], {"trusted":True},
        [["advance",["lam","u","C","u"]],["post","u"]]]
    assert all(r.startswith("invalid") for r in send("policy",malformed))
    # The old evidence has type P(step seed), not P(seed).
    bad = [list((direct|changes).items()) for changes in (
        {"advance":["lam","u","C","u"]},{"pre":"next","post":"base"},
        {"post":"base"},{"State":"P"},{"inv":"C"})]
    assert not accepted("policy",bad)
    machine = select("dispatch", ["permit","Policy","running","queued","Thread"],
                     ["ready","current","R","T","ticket"])
    hand = json.loads((EX/"Dispatch.json").read_text())
    assert machine==dict(hand)
    assert send("dispatch",[hand,list(machine.items())])[0].startswith("accepted ")
    assert not accepted("dispatch",[list((machine|{"running":"current","queued":"ready"}).items())])
    # Ignore the dependent ticket and both permutations are legal.
    pairs = [[("Thread","T"),("running",a),("queued",b)]
             for a,b in product(["current","ready"],repeat=2)]
    assert len(accepted("pair",pairs))==2
    assert not accepted("erased",pairs)
    assert not accepted("extra",pairs)
    print("720 orders, 64 mixed submissions, scope, stale evidence, unknown, linear and erased cases passed")


if __name__=="__main__":
    main()
