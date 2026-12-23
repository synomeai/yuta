"""Untrusted preview of unguarded unary equations. No type or proof checking."""
import re
from collections import Counter


def parse(src):
    tokens = iter(re.findall(r"\??[A-Za-z_]\w*|\S", src))
    def node():
        n=next(tokens,None)
        if not n or not re.fullmatch(r"\??[A-Za-z_]\w*",n):
            raise ValueError("expected a name")
        xs=[]
        end=next(tokens,None)
        if end=="(":
            while True:
                child,end=node()
                xs.append(child)
                if end==")":
                    break
                if end!=",":
                    raise ValueError("expected comma")
            end=next(tokens,None)
        return (n,tuple(xs)),end
    t,end=node()
    if end is not None:
        raise ValueError("unexpected token: "+end)
    return t


def show(t):
    return t[0]+("("+", ".join(map(show,t[1]))+")" if t[1] else "")


def walk(t):
    yield t[0]
    for x in t[1]:
        yield from walk(x)


def replace(t,values):
    if t[0] in values:
        return values[t[0]]
    return t[0],tuple(replace(x,values) for x in t[1])


def alternatives(t,lhs,arg):
    yield t
    if t==lhs:
        yield arg,()
    for i,x in enumerate(t[1]):
        for y in alternatives(x,lhs,arg):
            if x!=y:
                yield t[0], t[1][:i]+(y,)+t[1][i+1:]


def unify(pattern,value,terms):
    name,xs=pattern
    if name.startswith("?") and not xs:
        if name in terms:
            raise ValueError("repeated hole")
        terms[name]=show(value)
        return True
    return (name==value[0] and len(xs)==len(value[1])
            and all(unify(x,y,terms) for x,y in zip(xs,value[1])))


def report(spec,src,flags):
    head=re.match(r"\s*Spec\s+(\w+)\s*\{",spec)
    provider=re.match(r"\s*Impl\s+(\w+)\s*:\s*Spec\.(\w+)\s*\{",src)
    if not head or not provider or head[1]!=provider[2] or re.search(r"\bwhen\b",spec):
        raise ValueError("preview requires a matching spec without guards")
    ctors=set()
    for block in re.findall(r"\binductive\s+[^{}]+\{([^{}]*)\}",spec):
        ctors.update(re.findall(r"(?:^|;)\s*(\w+)",block))
    laws=re.findall(r"\blaw\s+(\w+)\s*:\s*([^=;]+)=([^;]+);",spec)
    if len(laws)!=len(re.findall(r"\blaw\b",spec)):
        raise ValueError("unsupported law")
    arms={}
    for fn,arg,case,body in re.findall(
            r"\bfn\s+(\w+)\s*\(\s*(\w+)\s*\)\s*\{\s*case\s+(\w+)\s*\{([^{}]*)\}\s*\}",src):
        if arg!=case or fn in arms:
            raise ValueError("unsupported function")
        arms[fn]=[(arg,parse(a),parse(b)) for a,b in re.findall(r"([^;=]+)=>([^;]+);",body)]
    groups=[]
    for law,left,right in laws:
        fn,args=parse(left)
        if len(args)!=1 or not arms.get(fn):
            raise ValueError("missing arm")
        lhs=args[0]
        rhs=parse(right)
        arg,pat,body=arms[fn].pop(0)
        fields=[n for n in walk(lhs) if n not in ctors]
        if len(set(fields))!=len(fields) or arg in fields or arg in ctors:
            raise ValueError("ambiguous binding")
        slots=[n for n in walk(body) if n.startswith("?")]
        rows=[]
        for term in alternatives(rhs,lhs,arg):
            whole=arg in walk(term)
            binding="whole" if whole else "fields"
            expected=replace(lhs,{n:("_",()) for n in fields}) if whole else lhs
            if pat!=expected:
                continue
            if Counter(n for n in walk(term) if n not in ctors)!=Counter([arg] if whole else fields):
                continue
            terms={}
            if not unify(body,term,terms):
                continue
            if all(k not in slots or (terms[k]==show(parse(v)) if flag=="--set" else binding==v)
                   for flag,k,v in flags):
                rows.append(dict(terms=terms,binding=binding))
        if not rows:
            raise ValueError("no preview row for "+law)
        groups.append(dict(law=law,input=show(lhs),holes=[dict(hole=n) for n in slots],rows=rows))
    if any(arms.values()):
        raise ValueError("extra arms")
    return dict(status="pending",spec=head[1],impl=provider[1],groups=groups,
                pendingProofs=[law for law,_,_ in laws])
