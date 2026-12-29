"""python3 Tests/random_defs.py SEED COUNT [--start I] [--batch 16] [--measure]
Replay one program: python3 Tests/random_defs.py SEED 1 --start I [--input J]
Print its source with --show. Use Tests/random_build.py for a long range.
A wrong answer returns 2 and is written, reduced, to .work/random/Small.yuta. Each invocation has a 275 second deadline.
Requires yuta, Node 22+, and for --measure the yuta-wasm link response file.
"""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import tempfile
import time
import sys
from copy import copy

import typed_random as base
import random_wasm as test
from build_scale import extract

W,B,L,P,F = "U64","Byte","Bytes","(U64,U64)","U64 -> U64"
MAX = base.MAX
WORK = test.WORK/"defs"


@dataclass(frozen=True)
class Expr:
    ty: str
    op: str
    key: object
    args: tuple = ()

    def show(self):
        k = self.key
        a = [x.show() for x in self.args]
        if self.op in ("var","num"):
            return str(k)
        if self.op=="match":
            arms = " ".join(f"{apply(tag,names)} => {v};" for (tag,names),v in zip(k,a[1:]))
            return f"match {a[0]} {{ {arms} }}"
        if self.op=="let":
            return f"{{ let {k}: {self.args[0].ty} = {a[0]}; {a[1]} }}"
        if self.op=="split":
            return f"{{ let pair{k[0]}: {P} = {a[0]}; let ({','.join(k)}) = pair{k[0]}; {a[1]} }}"
        if self.op=="lambda":
            return f"fn({k}) {{ {a[0]} }}"
        return apply(k,a)

    def shape(self):
        if self.op=="match":
            key = tuple((tag=="_",len(ns)) for tag,ns in self.key)
        elif self.op=="prim":
            key = self.key
        else:
            key = None
        return self.op,key,tuple(x.shape() for x in self.args)

    def reductions(self):
        for i,x in enumerate(self.args):
            if x.ty==self.ty:
                yield x
            for y in x.reductions():
                yield replace(self,args=self.args[:i]+(y,)+self.args[i+1:])


def apply(name,xs):
    return name+"("+",".join(xs)+")" if xs else name


def var(t,x):
    return Expr(t,"var",x)


def num(x,t=W):
    return Expr(t,"num",x)


def prim(k,*args):
    return Expr({"flipByte":B,"cat":L,"":P}.get(k,W),"prim",k,args)


def ctor(t,k,*args):
    return Expr(t,"ctor",k,args)


def match(x,*branches):
    return Expr(branches[0][2].ty,"match",tuple((tag,tuple(ns)) for tag,ns,_ in branches),
                (x,)+tuple(v for _,_,v in branches))


def wide(b):
    return prim("U64",*([num(0,B)]*7),b)


@dataclass(frozen=True)
class Function:
    name: str
    params: tuple
    body: Expr
    erased: tuple = ()
    generic: bool = False

    def show(self):
        args = ",".join(("index " if x in self.erased else "")+x+": "+t for x,t in self.params)
        return f"fn {self.name}{'[A]' if self.generic else ''}({args}): {self.body.ty} {{ {self.body.show()} }}"


# Values are integers, lists of bytes, (constructor, fields), pairs, and closures.
# No part of the evaluator consumes printed code.
def evaluate(fns,expr,env):
    op,k,args = expr.op,expr.key,expr.args
    def ev(x,scope=env):
        return evaluate(fns,x,scope)
    if op=="num":
        return k
    if op=="var":
        return env[k]
    if op=="lambda":
        return lambda v:ev(args[0],{**env,k:v})
    if op in ("let","split"):
        v = ev(args[0])
        return ev(args[1],{**env,**({k:v} if op=="let" else dict(zip(k,v,strict=True)))})
    if op=="match":
        v = ev(args[0])
        if args[0].ty==L:
            tag,fields = ("More",(v[0],v[1:])) if v else ("End",())
        elif args[0].ty in (B,"Bit"):
            tag,fields = str(v),()
        else:
            tag,fields = v
        for (label,names),arm in zip(k,args[1:],strict=True):
            if label=="_":
                return ev(arm)
            if tag==label:
                return ev(arm,{**env,**dict(zip(names,fields,strict=True))})
        raise ValueError(tag)
    vs = tuple(map(ev,args))
    if op=="ctor":
        if expr.ty==L:
            return [vs[0]]+vs[1] if vs else []
        return k,vs
    if op=="apply":
        return env[k](*vs)
    if op in ("call","partial"):
        f = fns[k.split("[")[0]]
        def invoke(*rest):
            return evaluate(fns,f.body,dict(zip((x for x,_ in f.params),vs+rest,strict=True)))
        return invoke() if op=="call" else invoke
    if k=="": return vs
    if k=="U64": return int.from_bytes(bytes(vs),"big")
    if k=="cat": return vs[0]+vs[1]
    if k=="flipByte": return 255-vs[0]
    if k=="flipU64": return MAX-vs[0]
    if k=="add": return (vs[0]+vs[1]) & MAX
    if k=="sub": return (vs[0]-vs[1]) & MAX
    raise ValueError(k)


class Program:
    def __init__(self,seed,index,small=False):
        self.small = small
        self.index = index
        self.r = random.Random(f"defs/{seed}/{index}")
        self.pick = self.r.choice
        self.serial = 0
        self.fns = {}
        self.data = {}
        self.linear = set()
        self.mode = self.pick(["fold","twice","mutual","tree","alias","direct","pool",
                               "closure","closure","row","table","poly","swap","deep"])
        if self.r.randrange(24)==0:
            self.mode = "limit"
        elif self.r.randrange(6)==0:
            self.mode = "pool"
        self.declarations()
        self.functions()

    def fresh(self):
        self.serial += 1
        return "v"+str(self.serial)

    def declarations(self):
        r = self.r
        types = ["D"+str(i) for i in range(r.randint(2,4))]
        for j,t in enumerate(types):
            choices = [B,W,W,L,P]+[u for u in self.data if u not in self.linear]
            if j==len(types)-1 and r.randrange(3)==0:
                t += "[U64]"
            fields = [()] + [tuple(self.pick(choices+[t,t]) for _ in range(r.randrange(5)))
                             for _ in range(r.randrange(6))]
            fields = [tuple(a for i,a in enumerate(fs) if a!=t or fs[:i].count(t)<2) for fs in fields]
            variant = r.randrange(5)
            if variant==0: fields = [()]*r.randint(2,6)
            if variant==1: fields = [tuple(self.pick(choices) for _ in range(r.randint(1,4)))]
            if variant==2: fields = [(),(self.pick(choices),)]
            if variant==3: fields = [(),(W,)*r.randint(2,4)]
            if "[" in t:
                fields = [(),("A",)+tuple(self.pick(choices) for _ in range(r.randrange(4)))]
            if j==0:
                if self.mode=="mutual": fields = [(),("D1",)]
                if self.mode in ("tree","alias"): fields = [(W,),(t,t)]
                if self.mode=="direct": fields = [(),(W,)]
                if self.mode=="pool": fields = [(),(W,),(W,W)]
                if self.mode=="limit": fields = [(),(t,)]
                if self.mode in ("direct","pool"): self.linear.add(t)
            if j==1 and self.mode=="mutual":
                t,fields = "D1",[(),(W,"D0")]
            if j==1 and self.mode=="pool":
                self.data["D1"] = [("0",()),("S",("D1",))]
                continue
            self.data[t] = [(f"K{j}x{i}",fs) for i,fs in enumerate(fields)]
        self.types = [W,B,L,P]+[t for t in self.data if t not in self.linear and not (self.mode=="pool" and t=="D1")]
        self.tags = {**self.data,L:[("End",()),("More",(B,L))]}

    def show(self):
        decls = []
        for t,arms in self.data.items():
            tag = "type" if t in self.linear else "data"
            cs = " ".join(apply(k,fs)+";" for k,fs in arms)
            if self.mode=="pool" and t=="D1":
                cs = "0; S(D1) = 1;"
            decls.append(f"{tag} {t.replace('[U64]','[A]')} {{ {cs} }}")
        return base.spec_module(f"C{self.index}", "  "+"\n  ".join(decls+[f.show() for f in self.fns.values()])+"\n")

    def shape(self):
        return tuple(f.body.shape() for f in self.fns.values())

    def add(self,name,params,body,erased=(),generic=False):
        self.fns[name] = Function(name,tuple(params),body,erased,generic)
        return self.fns[name]

    def op(self,x,y):
        return prim(self.pick(["add","sub"]),x,y)

    def cases(self,x,body,default=False):
        tags = self.tags[x.ty]
        out = []
        for i,(tag,ts) in enumerate(tags):
            if default and i and self.r.randrange(2):
                out.append(("_",(),body(i,{})))
                break
            local = {self.fresh():(W if t=="A" else t) for t in ts}
            out.append((tag,local,body(i,local)))
        return match(x,*out)

    def term(self,t,env,d):
        same = [var(t,x) for x,u in env.items() if t==u]
        if same and (not d or self.r.randrange(4)==0):
            return self.pick(same)
        def sub(u):
            return self.term(u,env,max(0,d-1))
        if d:
            rule = self.r.randrange(10)
            if rule==0:
                x = self.fresh()
                a = sub(self.pick(self.types))
                return Expr(t,"let",x,(a,self.term(t,{**env,x:a.ty},d-1)))
            if rule==1:
                xs = self.fresh(),self.fresh()
                return Expr(t,"split",xs,(sub(P),self.term(t,{**env,**dict.fromkeys(xs,W)},d-1)))
            if rule in (2,3):
                opts = [var(u,x) for x,u in env.items() if u in self.tags or u==B]
                if opts:
                    m = self.pick(opts)
                    if m.ty==B:
                        return match(m,("0",(),sub(t)),("1",(),sub(t)),("_",(),sub(t)))
                    return self.cases(m,lambda i,local:self.term(t,{**env,**local},d-1),True)
            if rule==4:
                fs = [f for f in self.fns.values() if f.body.ty==t and not f.generic
                      and not any(u in self.linear for _,u in f.params)]
                if fs:
                    f = self.pick(fs)
                    return Expr(t,"call",f.name,tuple(sub(u) for _,u in f.params))
        if t==W:
            if d:
                h = [x for x,u in env.items() if u==F]
                if h and self.r.randrange(2):
                    return Expr(W,"apply",self.pick(h),(sub(W),))
                if self.r.randrange(3)==0: return wide(sub(B))
                return self.op(sub(W),sub(W))
            return num(self.pick(base.EDGES+[self.r.getrandbits(64)]))
        if t==B:
            return prim("flipByte",sub(B)) if d else num(self.r.randrange(256),B)
        if t==P: return prim("",sub(W),sub(W))
        if t==F:
            x = self.fresh()
            return Expr(F,"lambda",x,(self.op(var(W,x),sub(W)),))
        if t==L and d and self.r.randrange(3)==0:
            return prim("cat",sub(L),sub(L))
        arms = self.tags[t]
        tag,ts = self.pick(arms) if d else arms[0]
        return ctor(t,tag,*(sub(W if u=="A" else u) for u in ts))

    def observe(self,v,x):
        if v.ty==W: return v
        if v.ty==B: return wide(v)
        if v.ty==F:
            f = self.fresh()
            return Expr(W,"let",f,(v,Expr(W,"apply",f,(x,))))
        if v.ty==P:
            a,b = self.fresh(),self.fresh()
            return Expr(W,"split",(a,b),(v,prim("sub",var(W,a),var(W,b))))
        def branch(i,local):
            vs = [var(t,k) for k,t in local.items() if t in (B,W,P)]
            return self.op(num(i+1),self.observe(self.pick(vs),x)) if vs else num(i+1)
        return self.cases(v,branch)

    def functions(self):
        r = self.r
        x,a = var(W,"x"),var(L,"a")
        env = {"a":L,"x":W}
        # Function values can be either a partial application or a lexical closure.
        p,q = var(W,"p"),var(W,"q")
        self.add("mix",[("p",W),("q",W)],self.op(p,self.op(q,num(r.randrange(256))) if r.randrange(2) else q))
        val = self.special(a,x)
        count = r.randint(max(3,len(self.fns)+1),8)
        if self.small:
            count = min(count,len(self.fns)+self.pick([1,1,2]))
        while len(self.fns)+1<count:
            name = "f"+str(len(self.fns))
            ts = [self.pick(self.types+[W,F]) for _ in range(r.randint(1,5))]
            if len(ts)>1 and r.randrange(3)==0: ts[1]=ts[0]=W
            params = {self.fresh():t for t in ts}
            erased = (next(iter(params)),) if ts[0]==W and r.randrange(3)==0 else ()
            live = {k:t for k,t in params.items() if k not in erased}
            t = self.pick(self.types+[W,F])
            body = self.term(t,live,r.randint(1,2 if self.small else 3))
            args = tuple(self.term(u,env,0 if self.small else 1) for u in ts)
            self.add(name,params.items(),body,erased)
            val = self.op(val,self.observe(Expr(t,"call",name,args),x))
        self.add("go",env.items(),val)

    def special(self,a,x):
        mode,r = self.mode,self.r
        env = {"a":L,"x":W}
        z = self.term(W,env,r.randint(1,2))
        v,b,t = var(W,"v"),var(B,"b"),var(L,"t")
        if mode=="limit":
            d = "D0"
            u = var(d,"u")
            self.add("grow0",[("u",d)],ctor(d,"K0x1",u))
            for j in range(1,5):
                body = u
                for _ in range(r.choice([5,5,6])):
                    body = Expr(d,"call",f"grow{j-1}",(body,))
                self.add(f"grow{j}",[("u",d)],body)
            step0 = Expr(W,"call","down",(var(d,"s"),self.op(v,num(r.randint(1,7)))))
            self.add("down",[("u",d),("v",W)],match(u,("K0x0",(),v),("K0x1",("s",),step0)))
            return Expr(W,"call","down",(Expr(d,"call","grow4",(ctor(d,"K0x0"),)),z))
        if mode in ("mutual","tree","alias"):
            return self.recdata(x,z)
        if mode in ("direct","pool"):
            return self.recycle(a,x,z)
        if mode=="poly":
            self.add("keep",[("i",W),("u","A")],var("A","u"),("i",),True)
            u = self.pick([B,W,L,P])
            v0 = self.term(u,env,2)
            return self.op(Expr(W,"call","keep[U64]",(x,z)),
                           self.observe(Expr(u,"call",f"keep[{u}]",(z,v0)),x))
        if mode=="row":
            y = b if r.randrange(2) else prim("flipByte",b)
            step = ctor(L,"More",y,Expr(L,"call","walk",(t,)))
            self.add("walk",[("a",L)],match(a,("End",(),ctor(L,"End")),("More",("b","t"),step)))
            return self.observe(prim("cat",Expr(L,"call","walk",(a,)),a),x)
        params = {"a":L,"v":W}
        start = {"a":a,"v":z}
        end = v
        step = {"a":t,"v":self.op(v,wide(b))}
        if mode in ("fold","swap","deep","twice","closure"):
            live = {"v":W,"b":B,"t":L}
            if r.randrange(2):
                end = self.op(v,self.term(W,{"v":W},r.randrange(2)))
            if r.randrange(2):
                step["v"] = self.op(step["v"],self.term(W,live,r.randrange(2)))
            if r.randrange(3)==0:
                step["v"] = match(t,("End",(),v),("_",(),step["v"])) if self.small else match(b,("0",(),v),("1",(),self.op(v,num(1))),("_",(),step["v"]))
        if mode=="closure":
            params["h"]=F
            h = var(F,"h")
            u = var(W,"u")
            fn = Expr(F,"lambda","u",(self.op(self.op(x,u),z),))
            partial = Expr(F,"partial","mix",(z,))
            start["h"] = match(a,("End",(),partial),("More",("c","s"),fn))
            step.update(h=h,v=Expr(W,"apply","h",(step["v"],)))
            end = Expr(W,"apply","h",(v,))
        if mode=="swap":
            params["w"]=W
            start["w"]=prim("add",x,num(257))
            step.update(w=v,v=self.op(var(W,"w"),wide(b)))
            end = prim("sub",v,var(W,"w"))
        order = list(params)
        r.shuffle(order)
        def call(vs):
            return Expr(W,"call","walk",tuple(vs[k] for k in order))
        arm = call(step)
        if mode=="twice":
            arm = self.op(arm,call({**step,"v":prim("flipU64",v)}))
        if mode in ("fold","deep"):
            arm = self.op(arm,self.term(W,{"b":B,"v":W,"t":L},r.randint(1,2)))
        if mode=="table":
            # Byte literal tests are compiled through a table.
            self.add("hit",[("b",B)],match(b,("0",(),num(1,"Bit")),("_",(),num(0,"Bit"))))
            arm = match(Expr("Bit","call","hit",(b,)),("0",(),arm),("1",(),self.op(v,num(1))))
        if mode=="fold" and r.randrange(2):
            arm = match(a,("End",(),v),("More",("h","r"),self.op(arm,wide(var(B,"h")))))
        if mode not in ("table","twice") and r.randrange(3)==0:
            alt = self.pick([end,call({**step,"v":v})])
            arm = match(t,("End",(),alt),("_",(),arm))
        self.add("walk",[(k,params[k]) for k in order],match(a,("End",(),end),("More",("b","t"),arm)))
        return call(start)

    def recdata(self,x,z):
        d = "D0"
        v = var(d,"v")
        if self.mode=="mutual":
            w = var("D1","w")
            self.add("left",[("v",d)],match(v,("K0x0",(),num(self.r.randrange(5))),
                     ("K0x1",("w",),Expr(W,"call","right",(w,)))))
            self.add("right",[("w","D1")],match(w,("K1x0",(),num(1)),
                     ("K1x1",("p","v"),self.op(var(W,"p"),Expr(W,"call","left",(v,))))))
            value = ctor(d,"K0x0")
            for _ in range(self.r.randint(1,4)):
                value = ctor(d,"K0x1",ctor("D1","K1x1",self.pick([x,z]),value))
            return Expr(W,"call","left",(value,))
        def read(node):
            return Expr(W,"call","read",(node,))
        l,r = var(d,"l"),var(d,"r")
        self.add("read",[("v",d)],match(v,("K0x0",("p",),var(W,"p")),
                 ("K0x1",("l","r"),self.op(read(l),read(r)))))
        def tree(n):
            if not n or self.r.randrange(4)==0:
                return ctor(d,"K0x0",self.pick([x,z]))
            return ctor(d,"K0x1",tree(n-1),tree(n-1))
        value = ctor(d,"K0x1",tree(2),tree(1))
        if self.mode=="tree": return read(value)
        new = ctor(d,"K0x0",self.op(var(W,"p"),num(self.pick([1,255,256]))))
        self.add("edit",[("v",d)],match(v,("K0x0",("p",),new),
                 ("K0x1",("l","r"),ctor(d,"K0x1",Expr(d,"call","edit",(l,)),r))))
        return Expr(W,"let","v",(value,prim("sub",read(Expr(d,"call","edit",(v,))),read(v))))

    def recycle(self,a,x,z):
        d = "D0"
        v,t,p = var(d,"v"),var(L,"t"),var(W,"p")
        pool = self.mode=="pool"
        empty = ctor(d,"K0x0")
        if pool:
            self.add("length",[("a",L)],match(a,("End",(),ctor("D1","0")),
                ("More",("b","t"),ctor("D1","S",Expr("D1","call","length",(t,))))))
            t = var("D1","t")
        def loop(row,c):
            return Expr(d,"call","loop",(row,c))
        new = self.op(p,num(self.r.randint(1,9)) if pool else wide(var(B,"b")))
        q = var(W,"q")
        arms = [("K0x0",(),loop(t,ctor(d,"K0x1",num(self.r.randint(1,9)))))]
        read = [("K0x0",(),z if pool else x),("K0x1",("p",),p)]
        if pool:
            arms.extend([("K0x1",("p",),loop(t,ctor(d,"K0x2",new,p))),
                         ("K0x2",("p","q"),loop(t,ctor(d,"K0x1",self.op(new,q))))])
            read.append(("K0x2",("p","q"),self.op(p,q)))
        else:
            arms.append(("K0x1",("p",),loop(t,ctor(d,"K0x1",new))))
        step = match(v,*arms)
        if pool:
            self.add("loop",[("n","D1"),("v",d)],match(var("D1","n"),("0",(),v),("S",("t",),step)))
            a = Expr("D1","call","length",(a,))
        else:
            self.add("loop",[("a",L),("v",d)],match(a,("End",(),v),("More",("b","t"),step)))
        return match(loop(a,empty if pool else ctor(d,"K0x1",z)),*read)

    def answer(self,row,x):
        return evaluate(self.fns,self.fns["go"].body,{"a":row,"x":x})


def samples(seed,p):
    r = random.Random(f"args/{seed}/{p.index}")
    rows = [[],[0],[1],[255],[1,0,255],list(r.randbytes(4))]
    if p.mode=="deep":
        rows.append([r.randrange(256)]*76)
    elif not p.small and p.mode not in ("twice","limit"):
        rows.extend([[1]*15+[0],list(r.randbytes(17))])
    xs = r.sample(base.EDGES+[r.getrandbits(64)],len(rows))
    return [base.Case(p.index,p.mode,"",row,x) for row,x in zip(rows,xs)]


def batch(ps):
    return base.program([base.Case(p.index,p.mode,p.show(),[],0) for p in ps])


def compare(d,ps,inputs,measure=False,binary=test.YUTA):
    src,out,wasm = d/"Case.yuta",d/"out",d/"out.wasm"
    src.write_text(batch(ps))
    out.unlink(missing_ok=True)
    files = [*base.WORD,src]
    stdin = "".join(c.line(i) for i,cs in enumerate(inputs) for c in cs)
    run,answers,re = test.invoke([test.YUTA,"run",*files,"--","Batch.test","-"],stdin)
    build,_,be = test.invoke([binary,"build",*files,"--",out,"--","Batch.test"])
    if run or build:
        msg = "\n".join(s for s in (re+"\n"+be).splitlines() if not s.startswith("experimental:")).strip()
        status = "both" if run and build else "run" if run else "build"
        if 124 in (build,run): status = "timeout"
        elif "memory limit" in msg: status = "memory"
        elif max(build,run)>1: status = "trap"
        elif status=="both" and len(ps)==1 and test.invoke([test.YUTA,*files])[0]==1:
            status = "invalid"
        return status,msg,{}
    code,layout = extract(out)
    wasm.write_bytes(code)
    data = [[i,c.row,str(c.x)] for i,cs in enumerate(inputs) for c in cs]
    st,raw,err = test.invoke(["node","--max-old-space-size=1024","-e",base.NODE,wasm],json.dumps(data))
    if st:
        return ("timeout" if st==124 else "memory" if "memory limit" in err else "trap"),err,{}
    hits = {key:layout["reuse"][key] for key in ("direct","workers")}
    result = []
    for a,line in zip(answers.splitlines(),raw.splitlines(),strict=True):
        got,used = json.loads(line)
        result.append((int(a),int(got) if used is not None else got))
    if measure:
        st,raw,err = test.invoke([d/"rows","--stats",*files,"--","Batch.test"])
        if st: raise RuntimeError(err)
        hits.update(zipkeys(json.loads(raw)))
    return "ok",result,hits


def zipkeys(values):
    return dict(zip("tail indirect many table limit shared pool saves".split(),values,strict=True))


def reason(msg):
    first = msg.strip().split("\n")[0]
    first = re.sub(r"^.*?Case\.yuta:\d+:\d+: (Batch.test: cannot compile to WebAssembly: )?","",first)
    return re.sub(r"\b[CDv]\d+\b","#",first)


def digest(obj):
    return hashlib.sha256(repr(obj).encode()).hexdigest()


def shrink(d,p,c,want):
    # Keep the same failure class, including which engines disagree.
    until = min(time.monotonic()+110,base.DEADLINE-2)
    def fails(q,y):
        if time.monotonic()>=until:
            return False
        st,res,_ = compare(d,[q],[[y]])
        if st!="ok":
            return (st,reason(res))==want
        if want[0]!="wrong": return False
        try:
            return verdict(q,y,*res[0])==want
        except (KeyError,TypeError,ValueError,IndexError):
            return False
    width = len(c.row)
    while width:
        i = 0
        while i+width<=len(c.row) and time.monotonic()<until:
            y = replace(c,row=c.row[:i]+c.row[i+width:])
            if fails(p,y): c = y
            else: i += width
        width //= 2
    for x in (0,1,255):
        if x<c.x and fails(p,replace(c,x=x)): c = replace(c,x=x)
    def smaller(**fields):
        q = copy(p)
        q.__dict__.update(fields)
        return q
    for name in reversed(p.fns):
        if time.monotonic()>=until: break
        while True:
            for e in p.fns[name].body.reductions():
                if time.monotonic()>=until: break
                q = smaller(fns={**p.fns,name:replace(p.fns[name],body=e)})
                if fails(q,c):
                    p = q
                    break
            else: break
            if time.monotonic()>=until: break
    for key in ("fns","data"):
        for k in reversed(getattr(p,key)):
            if k=="go": continue
            items = getattr(p,key).copy()
            del items[k]
            q = smaller(**{key:items})
            if fails(q,c): p = q
    return p,c


def verdict(p,c,u,v):
    if isinstance(v,str): return "trap",v
    w = p.answer(c.row,c.x)
    if u==v==w: return "ok",""
    return "wrong",("python" if u==v else "wasm" if u==w else "run" if v==w else "all")


def save(path,ps,c,slot,cmd,detail):
    path.write_text(batch(ps)+"// "+c.line(slot).strip()+"\n// "+cmd+"\n// "+str(detail).replace("\n"," ")+"\n")


class Suite:
    def __init__(self,d,args):
        self.d,self.args = d,args
        self.counts,self.hits,self.reasons = Counter(),Counter(),Counter()
        self.programs,self.shapes = set(),set()
        self.groups = 0

    def replay(self,i,j):
        return (f"python3 Tests/random_defs.py {self.args.seed} 1 --start {i} --input {j}"
                +(" --small" if self.args.small else ""))

    def failure(self,p,c,j,status,msg):
        key = status+" "+reason(msg)
        if not self.reasons[key]:
            print(key,self.replay(p.index,j),flush=True)
        self.reasons[key] += 1
        self.counts[status] += 1
        path = WORK/(status+"-"+digest(key)[:14]+".yuta")
        if not path.exists() or len(batch([p]))<len(path.read_text().partition("//")[0]):
            save(path,[p],c,0,self.replay(p.index,j),msg)

    def check(self,ps,css):
        st,res,hits = compare(self.d,ps,css,self.args.measure)
        if st!="ok":
            if len(ps)>1:
                self.counts["splits"] += 1
                m = len(ps)//2
                self.check(ps[:m],css[:m])
                self.check(ps[m:],css[m:])
                return
            self.failure(ps[0],css[0][0],self.args.input or 0,st,res)
            return
        self.groups += 1
        self.hits.update(hits)
        it = iter(res)
        for slot,(p,cs) in enumerate(zip(ps,css,strict=True)):
            bad = False
            for j,c in enumerate(cs,self.args.input or 0):
                u,v = next(it)
                status,who = verdict(p,c,u,v)
                self.counts["pairs"] += 1
                if status=="wrong":
                    cmd = self.replay(p.index,j)
                    detail = (u,v,p.answer(c.row,c.x))
                    note = f"誤答候補 {who} {cmd} run/Wasm/Python {detail}"
                    print(note,flush=True)
                    with (test.REPORT/"found.txt").open("a") as f:
                        print(note,file=f)
                    save(test.REPORT/"Batch.yuta",ps,c,slot,cmd,detail)
                    base.DEADLINE = min(base.DEADLINE,time.monotonic()+120)
                    st,rs,_ = compare(self.d,[p],[[c]])
                    if st=="ok" and verdict(p,c,*rs[0])==(status,who):
                        q,y = shrink(self.d,p,c,(status,who))
                        save(test.REPORT/"Small.yuta",[q],y,0,cmd,compare(self.d,[q],[[y]])[1])
                    raise SystemExit(2)
                if status=="trap" and not bad:
                    self.failure(p,c,j,status,who)
                    bad = True
            if not bad: self.counts["ok"] += 1

    def run(self):
        a = self.args
        for lo in range(a.start,a.start+a.count,a.batch):
            if time.monotonic() > base.DEADLINE-100:
                print("stopped before",lo,flush=True)
                break
            ps = [Program(a.seed,i,a.small) for i in range(lo,min(lo+a.batch,a.start+a.count))]
            ps.sort(key=lambda p:p.mode=="limit")
            css = [samples(a.seed,p) for p in ps]
            if a.input is not None:
                css = [[cs[a.input]] for cs in css]
            if a.show:
                print(batch(ps))
                for i,cs in enumerate(css):
                    for c in cs: print(c.line(i),end="",file=sys.stderr)
                return 0
            # The inline budget is module-wide. Exercise exhaustion at the end,
            # so ordinary bodies get a chance to use the initial allowance.
            self.check(ps,css)
            for p in ps:
                self.programs.add(digest(p.show().partition("{")[2]))
                self.shapes.add(digest(p.shape()))
                self.counts["mode."+p.mode] += 1
            print("through",max(p.index for p in ps),"ok",self.counts["ok"],"pairs",self.counts["pairs"],flush=True)
        print(json.dumps(dict(counts=self.counts,hits=self.hits,groups=self.groups,reasons=self.reasons,
                              programs=len(self.programs),shapes=len(self.shapes),
                              seconds=round(time.monotonic()-a.begin,2))),flush=True)
        return int(any(self.counts[k] for k in ("trap","invalid","memory","timeout","run","both")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed",type=int,nargs="?",default=743)
    parser.add_argument("count",type=int,nargs="?",default=12)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--batch",type=int,default=12)
    parser.add_argument("--input",type=int)
    parser.add_argument("--measure",action="store_true")
    parser.add_argument("--show",action="store_true")
    parser.add_argument("--small",action="store_true",help="bias towards small function graphs and six inputs")
    a = parser.parse_args()
    if min(a.count,a.batch)<1 or min(a.start,a.input or 0)<0:
        parser.error("invalid range")
    a.begin = time.monotonic()
    base.DEADLINE = a.begin+275
    sys.setrecursionlimit(30000)
    WORK.mkdir(exist_ok=True,parents=True)
    if shutil.disk_usage(WORK).free < 5*1024**3: raise SystemExit("disk limit")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        d = Path(tmp)
        os.environ.update(TMPDIR=tmp,LEAN_NUM_THREADS="2",LEAN_PATH=str(base.ROOT/".lake/build/lib/lean"))
        if a.measure and not a.show: base.probe(d)
        return Suite(d,a).run()


if __name__=="__main__":
    sys.exit(main())
