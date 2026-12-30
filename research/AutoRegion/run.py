"""Compile without samples; optionally verify with tab-separated yuta inputs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from derive import Compiler, Unsupported
from dps import DPS,Scoped,Pooled

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

def invoke(cmd, data=""):
    r = subprocess.run(cmd,cwd=ROOT,text=True,input=data,capture_output=True,timeout=120)
    if r.returncode:
        raise RuntimeError(f"{cmd} exited {r.returncode}\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")
    return r.stdout.splitlines()

def extract(path,key,rows,raw=False,fused=False,cross=False,deforest=False,unified=False):
    data = "".join("\t".join(row)+"\n" for row in rows)
    with tempfile.TemporaryDirectory() as temp:
        build = Path(os.environ.get("AUTO_REGION_BUILD", temp))
        cmd = ["env",f"LEAN_PATH={build}"+os.pathsep+os.environ.get("LEAN_PATH",""),
               "lake","env","lean"]
        if build == Path(temp):
            invoke(["lake","build","-q","Yuta.Surface.Runs","Yuta.Surface.Observation","Yuta.Surface.Closed","Yuta.Surface.Parse"])
            for module in ("Optimize","Inference","SourceRule","Cut","TreeShape","Fusion","Cross","Chain",
                           "Deforest","Branch","Unified","Extract"):
                invoke([*cmd,"-o",build/(module+".olean"),HERE/(module+".lean")])
        driver = Path(temp)/"Driver.lean"
        driver.write_text("import Extract\n")
        flags = [flag for flag,on in (("--unified",unified),("--deforest",deforest),("--cross",cross),
                                      ("--fused",fused),("--raw",raw)) if on][:1]
        lines = invoke([*cmd,"--run",driver,*flags,path,key],data)
    first,*samples = map(json.loads,lines)
    width,table,arity = first
    if not table[-1] or len(table[-1][0]) != arity:
        raise Unsupported("function-valued result or indirect entry")
    if len(samples) != len(rows):
        raise RuntimeError("missing input")
    if rows:
        actual = invoke([ROOT/".lake/build/bin/yuta","run",path,"--",key,"-"],data)
        if actual != [s[2] for s in samples]:
            raise RuntimeError("surface result mismatch")
    return width,table,samples

def wire(c,v):
    if v is None:
        return [0]
    if not isinstance(v,list):
        raise Unsupported("function in data")
    k,j,fields = v
    return [c.family(k),j,len(fields)]+[n for x in fields for n in wire(c,x)]

def check(c,src,samples,sanitize=False):
    with tempfile.TemporaryDirectory() as t:
        path = Path(t)/"trial.c"
        path.write_text(src)
        flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
        invoke(["cc","-std=c11","-O1","-Wall","-Werror","-Wno-unused-variable",
                "-Wno-unused-function",*flags,path,"-o",path.with_suffix("")])
        data = [len(samples)]
        for args,_,_ in samples:
            if len(args)!=len(c.entry.args):
                raise Unsupported("wrong input arity")
            for v in args:
                data.extend(wire(c,v))
        lines = invoke([path.with_suffix("")]," ".join(map(str,data)))
        if len(lines)!=len(samples):
            raise RuntimeError("output length")
        stats = []
        for line,(_,expected,label) in zip(lines,samples):
            out,counts = line.split("|")
            if list(map(int,out.split())) != wire(c,expected):
                raise RuntimeError(f"native output mismatch for {label}: {line}")
            stats.append(tuple(map(int,counts.split())))
        return stats

def compile_file(path,key,rows=(),sanitize=False,output=None,strategy="original"):
    direct = {"dps":DPS,"scoped":Scoped,"pooled":Pooled,"fused":Scoped,"cross":Scoped,"deforest":Scoped,"unified":Scoped}.get(strategy)
    width,table,samples = extract(path,key,rows,raw=direct is not None,
                                 fused=strategy=="fused",cross=strategy=="cross",
                                 deforest=strategy=="deforest",unified=strategy=="unified")
    c = direct(table) if direct else Compiler(table,tail=strategy=="tail")
    c.width = max(c.width,width)
    src = c.render()
    if output:
        output.write_text(src)
    if not samples:
        return c,[],[]
    if strategy in ("fused","cross","deforest","unified"):
        base = Scoped(extract(path,key,[],raw=True,fused=strategy=="cross",
                              cross=strategy=="deforest",deforest=strategy=="unified")[1])
    else:
        base = type(c)(table,False)
    base.width = max(base.width,width)
    return c,check(c,src,samples,sanitize),check(base,base.render(),samples,sanitize)

if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path)
    p.add_argument("function")
    p.add_argument("--test",action="store_true",help="read tab-separated arguments from stdin")
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--strategy",choices=["original","tail","dps","scoped","pooled","fused","cross","deforest","unified"],default="original")
    p.add_argument("-o",type=Path)
    a = p.parse_args()
    rows = [line.rstrip("\n").split("\t") for line in sys.stdin] if a.test else []
    c,stats,base = compile_file(a.file.resolve(),a.function,rows,a.sanitize,a.o,a.strategy)
    print(json.dumps(c.report(),indent=2))
    if stats:
        print("allocated overwritten scratch_released output peak")
        for row in stats:
            print(*row)
