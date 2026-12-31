"""B4.3e. Exact finite Boolean completion relations. No external solver.

Terminals 0 and 1 mean impossible and unconstrained. A node number is
meaningful only inside one Arena with one fixed receiver ordering.
"""
from functools import cache


class Limit(Exception):
    """Unfinished computation, never a negative answer."""


class Arena:
    def __init__(self, names, limit=200_000):
        self.names = tuple(names)
        self.n = len(self.names)
        self.pos = {x:i for i,x in enumerate(self.names)}
        if len(self.pos) != self.n:
            raise ValueError("duplicate variable")
        self.nodes = [(self.n,0,0), (self.n,1,1)]
        self.unique = {}
        self.limit = limit
        self.memo = {}
        self.visits = 0

    def node(self, i, lo, hi):
        if lo == hi:
            return lo
        key = i,lo,hi
        if key not in self.unique:
            if len(self.unique) >= self.limit:
                raise Limit("decision node budget")
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def literal(self, x, value=1):
        if value not in (0,1):
            raise ValueError("non-Boolean value")
        return self.node(self.pos[x],1-value,value)

    def apply(self, op, a, b):
        if a>b:
            a,b = b,a
        if op == "and":
            if not a or a==b: return a
            if a==1: return b
        elif op == "or":
            if a==0 or a==b: return b
            if a==1: return 1
        elif op == "xor":
            if not a: return b
            if a==b: return 0
        else:
            raise ValueError(op)
        key = op,a,b
        if key not in self.memo:
            self.visits += 1
            i,l,h = self.nodes[a]
            j,r,s = self.nodes[b]
            if i<j: r=s=b
            if j<i: l=h=a
            self.memo[key] = self.node(min(i,j),self.apply(op,l,r),self.apply(op,h,s))
        return self.memo[key]

    def meet(self, *roots):
        r=1
        for b in roots:
            r=self.apply("and",r,b)
        return r

    def neg(self, r):
        return self.apply("xor",1,r)

    def equal(self, x, y):
        return self.neg(self.apply("xor",self.literal(x),self.literal(y)))

    def cube(self, fixed):
        r=1
        for x in sorted(fixed,key=self.pos.get,reverse=True):
            r=self.meet(r,self.literal(x,fixed[x]))
        return r

    def project(self, root, keep):
        visible = {self.pos[x] for x in keep}
        @cache
        def go(r):
            if r<2: return r
            self.visits += 1
            i,l,h=self.nodes[r]
            if i in visible:
                return self.node(i,go(l),go(h))
            return self.apply("or",go(l),go(h))
        return go(root)

    def count(self, root):
        @cache
        def go(r):
            if r<2: return r
            i,l,h=self.nodes[r]
            return sum(go(c) << (self.nodes[c][0]-i-1) for c in (l,h))
        return go(root) << self.nodes[root][0]

    def size(self, root):
        todo,seen=[root],set()
        while todo:
            r=todo.pop()
            if r<2 or r in seen: continue
            seen.add(r)
            todo.extend(self.nodes[r][1:])
        return len(seen)

    def pick(self, root):
        if not root: raise ValueError("empty")
        model=dict.fromkeys(self.names,0)
        while root>=2:
            i,l,h=self.nodes[root]
            model[self.names[i]]=int(not l)
            root=l or h
        return model

    def check(self, root, point):
        steps=0
        while root>=2:
            i,l,h=self.nodes[root]
            b=point[self.names[i]]
            if b not in (0,1): raise ValueError("non-Boolean value")
            root=h if b else l
            steps+=1
        return bool(root),steps

    def split(self, root):
        """Finest independent product, with minimal forbidden partial assignments."""
        if not root: raise ValueError("inconsistent")
        blocks=[frozenset([x]) for x in self.names]
        cuts=[]
        while True:
            parts=[self.project(root,b) for b in blocks]
            # Every genuine row is in the product. Look for the converse failure.
            bad=self.meet(*parts,self.neg(root))
            if not bad: return list(zip(blocks,parts)),cuts
            core=self.pick(bad)
            for x in self.names:
                old=core.pop(x)
                if self.meet(root,self.cube(core)):
                    core[x]=old
            touched=[b for b in blocks if not b.isdisjoint(core)]
            assert len(touched)>=2
            blocks=[b for b in blocks if b not in touched]+[frozenset.union(*touched)]
            cuts.append(core)

    def route(self, lower, upper, authority):
        """Use verified inner and necessary outer relations. Re-run after each choice."""
        if self.meet(lower,self.neg(upper)):
            raise ValueError("inconsistent bounds")
        if not upper: return {"status":"inconsistent"}
        if not lower: return {"status":"unknown"}
        if set(authority)-set(self.names) or set(authority.values())-{"owner","agent"}:
            raise ValueError("invalid delegation")
        for x in sorted(authority,key=lambda x:(authority[x]!="owner",self.pos[x])):
            hi=[v for v in (0,1) if self.meet(upper,self.literal(x,v))]
            if len(hi)==1:
                continue
            # A genuine choice needs two supported witnesses, not two possible values.
            if not all(self.meet(lower,self.literal(x,v)) for v in hi):
                return {"status":"unknown","slot":x}
            return {"status":authority[x],"slot":x,
                        "witnesses":[self.pick(self.meet(lower,self.literal(x,v))) for v in hi]}
        return {"status":"machine","witness":self.pick(lower)}

    def forced(self, lower, upper):
        if not lower or self.meet(lower,self.neg(upper)):
            raise ValueError("need a witness and consistent bounds")
        point=self.pick(lower)
        return {x:v for x,v in point.items() if not self.meet(upper,self.literal(x,1-v))}

    def dialogue(self, root, visible, askable, limit=4096):
        """Minimize worst-case sequential questions, assuming truthful answers.
        This is an information bound, not a grant of decision authority.
        """
        if not root: return {"status":"inconsistent"}
        visible=set(visible)
        askable=tuple(dict.fromkeys(askable))
        if (visible|set(askable))-set(self.names): raise ValueError("unknown coordinate")
        ticks=0
        @cache
        def solve(r):
            nonlocal ticks
            ticks+=1
            if ticks>limit: raise Limit("dialogue budget")
            count=self.count(self.project(r,visible)) >> (self.n-len(visible))
            if count==1: return {"depth":0,"witness":self.pick(r)}
            best=None
            for x in askable:
                branches=[self.meet(r,self.literal(x,v)) for v in (0,1)]
                if not all(branches): continue
                children=[solve(b) for b in branches]
                if None in children: continue
                depth=1+max(c["depth"] for c in children)
                if best is None or depth<best["depth"]:
                    best=dict(depth=depth,slot=x,children=children)
                    if depth==(count-1).bit_length(): break
            return best
        try:
            tree=solve(root)
            return {"status":"exact","tree":tree} if tree else {"status":"insufficient"}
        except Limit:
            return {"status":"unknown"}

    def questions(self, root, visible, askable, limit=4096):
        """Find a minimum fixed question set determining all protected outputs.

        Separate two completions differing on a protected output. A solution must
        ask at least one coordinate on which that pair differs. Use two residual
        nodes to avoid enumerating the set of completions.
        """
        if not root: return {"status":"inconsistent"}
        visible=set(visible)
        askable=tuple(dict.fromkeys(askable))
        if (visible|set(askable))-set(self.names): raise ValueError("unknown coordinate")
        ticks=0
        def witness(tied):
            @cache
            def pair(a,b,i,diff):
                nonlocal ticks
                ticks+=1
                if ticks>limit: raise Limit("question search")
                if not a or not b: return None
                if i==self.n: return ((),()) if diff else None
                x=self.names[i]
                def children(r):
                    j,l,h=self.nodes[r]
                    return (l,h) if j==i else (r,r)
                aa,bb=children(a),children(b)
                for u,v in ((0,0),(1,1),(0,1),(1,0)):
                    if x in tied and u!=v: continue
                    rest=pair(aa[u],bb[v],i+1,diff or (x in visible and u!=v))
                    if rest is not None: return ((u,)+rest[0],(v,)+rest[1])
                return None
            return pair(root,root,0,False)
        best=None
        tried=set()
        def solve(tied):
            nonlocal best
            if tied in tried or (best is not None and len(tied)>=len(best)): return
            tried.add(tied)
            w=witness(tied)
            if w is None:
                best=tied
                return
            for x in askable:
                if w[0][self.pos[x]]!=w[1][self.pos[x]]:
                    solve(tied|{x})
        try:
            failure=witness(set(askable))
            if failure is not None:
                return {"status":"insufficient","pair":[dict(zip(self.names,p)) for p in failure]}
            solve(frozenset())
            return {"status":"exact","questions":[x for x in askable if x in best]}
        except Limit:
            return {"status":"unknown"}


def messages(arena, root, matrix, limit=10000):
    """Rows: front observations. Columns: later observations.
    Entries name Boolean decisions. Sharing a message identifies full rows.
    Test each partition against the original joint relation.
    """
    if not root: return {"status":"inconsistent"}
    if not matrix or len({len(row) for row in matrix})!=1:
        raise ValueError("nonempty rectangular matrix required")
    def partitions(n):
        if n==0:
            yield ()
            return
        for p in partitions(n-1):
            for j in range(max(p,default=-1)+2):
                yield p+(j,)
    best={}
    try:
        for i,p in enumerate(partitions(len(matrix)),1):
            if i>limit: raise Limit("partition budget")
            compact=root
            for j,group in enumerate(p):
                first=p.index(group)
                if first==j: continue
                for x,y in zip(matrix[first],matrix[j]):
                    compact=arena.meet(compact,arena.equal(x,y))
            for kind,ok in (("one",compact!=0),("all",compact==root)):
                k=max(p)+1
                if ok and (kind not in best or k<best[kind]["size"]):
                    best[kind]=dict(size=k,labels=p,retained=arena.count(compact))
        return dict(status="exact",tested=i,**best)
    except Limit:
        return {"status":"unknown"}


def analyze(spec,pins=None,limit=200_000):
    """Receiver fixes all constraints, public outputs and decision owners.
    Pins are trusted receiver decisions. Untrusted proposals must not be used as pins.
    """
    if set(spec)!={"variables","factors","protected","askable","authority"}:
        raise ValueError("unexpected basis fields")
    arena=Arena(spec["variables"],limit)
    public=spec["protected"]
    if set(public)!=set(spec["authority"]):
        raise ValueError("explicit authority required for every protected slot")
    if (set(public)|set(spec["askable"]))-set(arena.names):
        raise ValueError("unknown coordinate")
    try:
        root=1
        for rule in spec["factors"]:
            op,*args=rule
            if op=="equal":
                rel=arena.equal(*args)
            elif op=="fixed":
                x,v=args
                rel=arena.literal(x,v)
            elif op=="allow":
                cols,rows=args
                if len(set(cols))!=len(cols) or not set(cols)<=set(arena.names):
                    raise ValueError("invalid factor scope")
                rel=0
                for row in rows:
                    rel=arena.apply("or",rel,arena.cube(dict(zip(cols,row,strict=True))))
            else:
                raise ValueError("unsupported factor")
            root=arena.meet(root,rel)
        pins={} if pins is None else pins
        if not isinstance(pins,dict) or set(pins)-set(arena.names):
            raise ValueError("invalid assignment")
        root=arena.meet(root,arena.cube(pins))
        if not root: return {"status":"inconsistent"}
        parts,cuts=arena.split(root)
        def schedule(block,r):
            auth={x:v for x,v in spec["authority"].items() if x in block}
            result=arena.route(r,r,auth)
            def local(w):
                return {x:w[x] for x in arena.names if x in block}
            if result["status"]=="machine":
                result["witness"]=local(result["witness"])
                return result
            # Resolve owner decisions first, only inside this independent part.
            scope=[x for x in public if auth.get(x)==result["status"]]
            plan=arena.dialogue(r,scope,[x for x in spec["askable"] if x in scope])
            if plan["status"]=="exact":
                x=plan["tree"]["slot"]
                result.update(slot=x,depth=plan["tree"]["depth"],
                              witnesses=[local(arena.pick(arena.meet(r,arena.literal(x,v))))
                                         for v in (0,1)])
                return result
            return {"status":plan["status"],"authority":result["status"]}

        tasks=[dict(block=sorted(b),**schedule(b,r)) for b,r in parts]
        if all(t["status"]=="machine" for t in tasks):
            model={x:v for t in tasks for x,v in t["witness"].items()}
            assert arena.check(root,model)[0]
            result={"status":"machine","witness":model}
        else:
            result=next(t for who in ["owner","agent","insufficient","unknown"]
                        for t in tasks if t["status"]==who)
        # Advisory minimum ignoring authority. For a product, a key must
        # distinguish each block independently (fix all other coordinates).
        keys=[]
        qs={"status":"exact","questions":keys}
        for b,r in parts:
            ans=arena.questions(r,b.intersection(public),[x for x in spec["askable"] if x in b])
            if ans["status"]=="insufficient":
                base=arena.pick(root)
                qs={"status":"insufficient","pair":[{**base,**{x:w[x] for x in b}}
                                                   for w in ans["pair"]]}
                break
            if ans["status"]=="unknown":
                qs=ans
            else:
                keys.extend(ans["questions"])
        view=arena.project(root,public)
        return dict(status="exact",count=arena.count(root),
                    behaviors=arena.count(view) >> (arena.n-len(set(public))),
                    forced=arena.forced(root,root),blocks=[sorted(b) for b,_ in parts],
                    conflicts=cuts,questions=qs,tasks=tasks,next=result)
    except (Limit,RecursionError):
        return {"status":"unknown"}


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    ap=argparse.ArgumentParser()
    ap.add_argument("basis",type=Path)
    ap.add_argument("--pins",default="{}")
    ap.add_argument("--limit",type=int,default=200_000)
    args=ap.parse_args()
    def unique(entries):
        record=dict(entries)
        if len(record)!=len(entries): raise ValueError("duplicate key")
        return record
    try:
        out=analyze(json.loads(args.basis.read_text(),object_pairs_hook=unique),
                    json.loads(args.pins,object_pairs_hook=unique),args.limit)
    except (ValueError,KeyError,TypeError,OSError,RecursionError) as err:
        out=dict(status="invalid",detail=str(err))
    print(json.dumps(out,ensure_ascii=False,indent=2))
    raise SystemExit(dict(exact=0,inconsistent=1,invalid=2,unknown=3)[out["status"]])
