"""Run with --yuta /path/to/yuta for the actual B4.2 integration test."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
import re
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"Tools"))
import b43
import b43_preview

BASE=ROOT/"Examples"/"B43"
QUEUE=BASE/"Queue"
ROUTE=ROOT/"Examples"/"B42"
BINARY=None


class Local(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path=Path(tmp.name)
        self.out=self.path/"result"

    def generate(self, folder, flags=(), **options):
        return b43.complete(folder/"Spec.yuta",folder/"Draft.yuta",self.out,flags,
                            BINARY or "yuta-old",**options)

    def test_queue(self):
        d=self.generate(QUEUE,preview=True)
        self.assertEqual(d["status"],"unverified-preview")
        self.assertEqual(d["terms"],{"?kept":"current","?returned":"incoming"})
        for f in ("Impl.yuta","Proof.yuta"):
            self.assertEqual((self.out/f).read_bytes(),(QUEUE/"Preview"/f).read_bytes())
        with self.assertRaises(ValueError):
            self.generate(QUEUE,preview=True)

    def test_queue_six_inputs(self):
        # Independent evaluator of the two flat case arms, no type checking.
        self.generate(QUEUE,preview=True)
        source=(self.out/"Impl.yuta").read_text()
        arms={}
        for tag,fields,out,slots in re.findall(
                r"(\w+)\(([^()]+)\)\s*=>\s*(\w+)\(([^()]+)\);",source):
            arms[tag]=(fields.split(", "),out,slots.split(", "))
        def evaluate(tag,*pages):
            fields,out,slots=arms[tag]
            values=dict(zip(fields,pages,strict=True))
            return out,tuple(values[k] for k in slots)
        for x in ("P0","P1"):
            self.assertEqual(evaluate("Empty",x),("Enqueued",(x,)))
            for y in ("P0","P1"):
                self.assertEqual(evaluate("Full",x,y),("Busy",(x,y)))

    def test_rows(self):
        count=0
        for a,b,e in itertools.product(("A","src"),("A","src"),("whole","fields")):
            self.out=self.path/(a+b+e)
            flags=[("--set","?first",a),("--set","?second",b),("--binding","?first",e)]
            if (a,b,e) in {("src","A","whole"),("A","src","whole"),("A","A","fields")}:
                self.generate(ROUTE,flags,preview=True)
                self.assertIn(e+" A;",(self.out/"Proof.yuta").read_text())
                count+=1
            else:
                with self.assertRaises(ValueError):
                    self.generate(ROUTE,flags,preview=True)
                self.assertFalse(self.out.exists())
        self.assertEqual(count,3)

    def test_invalid_pin(self):
        for k,v in [("?returned","current"),("?unknown","incoming")]:
            with self.assertRaises(ValueError):
                self.generate(QUEUE,[("--set",k,v)],preview=True)

    def test_fixed_arm(self):
        (self.path/"Spec.yuta").write_text((QUEUE/"Spec.yuta").read_text())
        draft=(QUEUE/"Draft.yuta").read_text().replace("Enqueued(incoming)","Enqueued(P0)")
        (self.path/"Draft.yuta").write_text(draft)
        with self.assertRaises(ValueError):
            self.generate(self.path,preview=True)
        self.assertFalse(self.out.exists())

    def test_rejected_proposal(self):
        # Protocol test double. Never claim successful independent verification.
        calls=[]
        def run(args):
            calls.append(args[1])
            if args[1]=="goals":
                _,_,basis,draft,flag,name,value=args
                self.assertEqual(flag,"--set")
                return 3,b43.json.dumps(b43_preview.report(
                    basis.read_text(),draft.read_text(),[(flag,name,value)])),""
            self.assertEqual(args[3].read_text(),(QUEUE/"Preview/Impl.yuta").read_text())
            self.assertIn("fields Full",args[4].read_text())
            return 1,"","rejected"
        with self.assertRaises(b43.Pending):
            self.generate(QUEUE,run=run)
        self.assertEqual(calls,["goals","verify"])
        self.assertFalse(self.out.exists())

    def test_no_fallback(self):
        with self.assertRaises(b43.Pending):
            self.generate(QUEUE,run=lambda _: (1,"","budget"))
        self.assertFalse(self.out.exists())

    def test_queue_cycle(self):
        if not BINARY:
            self.skipTest("pass --yuta to run the queue cycle")
        folder=BASE/"Drain"
        result=self.generate(folder)
        self.assertEqual(result["status"],"proposed")
        self.assertEqual(len(result["terms"]),5)
        cmd=[BINARY,"verify",folder/"Spec.yuta",self.out/"Impl.yuta",self.out/"Proof.yuta"]
        def call(name,arg):
            return subprocess.check_output(cmd+[name,arg],text=True).strip()
        for x in ("P0","P1"):
            self.assertEqual(call("drain",call("offer",f"Empty({x})")),f"Taken({x})")
            for y in ("P0","P1"):
                receipt=call("drain",call("offer",f"Full({x}, {y})"))
                self.assertEqual(receipt,f"TakenWithReturn({x}, {y})")
        # A requested duplicate must never produce a verified proposal.
        self.out=self.path/"duplicate"
        with self.assertRaises(b43.Pending):
            self.generate(folder,[("--set","?retry","current")])
        self.assertFalse(self.out.exists())

    def test_independent_yuta(self):
        if not BINARY:
            self.skipTest("pass --yuta to test against the actual recipient")
        self.generate(QUEUE)
        cmd=[BINARY,"verify",QUEUE/"Spec.yuta",self.out/"Impl.yuta",self.out/"Proof.yuta"]
        for x in ("P0","P1"):
            for arg,expected in [(f"Empty({x})",f"Enqueued({x})")]+[
                    (f"Full({x}, {y})",f"Busy({x}, {y})") for y in ("P0","P1")]:
                self.assertEqual(subprocess.check_output(cmd+["offer",arg],text=True).strip(),expected)
        impl=self.out/"Impl.yuta"
        impl.write_text(impl.read_text().replace("Busy(current, incoming)","Busy(incoming, current)"))
        self.assertEqual(subprocess.run(cmd,capture_output=True).returncode,1)
        self.out=self.path/"routing"
        self.generate(ROUTE,[("--binding","?first","whole"),("--set","?second","A")])
        self.assertIn("Both(src, A)",(self.out/"Impl.yuta").read_text())


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--yuta")
    BINARY=p.parse_args().yuta
    unittest.main(argv=[sys.argv[0]],verbosity=2)
