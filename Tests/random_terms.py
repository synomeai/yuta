"""Typed productions shared by the short and long differential tests."""
from dataclasses import dataclass
import random
from typed_random import EDGES, MAX, KINDS, generate, spec_module

# The type on the left determines all subgoals on the right. The last
# component gives the denotation, independent of printing and the two VMs.
RULES = {
    "W": [
        ("add({},{})", "WW", lambda x,y: x+y),
        ("sub({},{})", "WW", lambda x,y: x-y),
        ("flipU64({})", "W", lambda x: ~x),
        ("wide({})", "B", int),
        ("applyOne({},{})", "FW", lambda f,x: f(x)),
        ("combine({})", "P", lambda p: p[0] - p[1][0] + p[1][1]),
        ("first({},{})", "LW", lambda a,x: x if not a else a[0]-x),
        ("keepIt[U64]({},{})", "WW", lambda _,x: x),
    ],
    "L": [("More({},{})", "BL", lambda b,a: [b]+a),
          ("cat({},{})", "LL", lambda a,b: a+b),
          ("keepIt[Bytes]({},{})", "WL", lambda _,a: a)],
    "B": [("flipByte({})", "B", lambda b: 255-b),
          ("low({})", "W", lambda x: x & 255)],
    "F": [("minus({})", "W", lambda x: lambda y: (x-y)&MAX),
          ("capture({})", "W", lambda x: lambda y: (y-x)&MAX)],
    "P": [("({},({},{}))", "WWW", lambda x,y,z: (x,(y,z)))],
}

@dataclass
class Term:
    ty: str
    fmt: str
    fn: object
    args: tuple = ()

    def show(self):
        return self.fmt.format(*(a.show() for a in self.args))

    def value(self, a, x):
        v = self.fn(*(t.value(a,x) for t in self.args)) if self.args else self.fn(a,x)
        return v & MAX if self.ty == "W" else v

    def simpler(self):
        for i,t in enumerate(self.args):
            if t.ty == self.ty:
                yield t
            for u in t.simpler():
                yield Term(self.ty,self.fmt,self.fn,self.args[:i]+(u,)+self.args[i+1:])

DEFS = """
  fn wide(v: Byte): U64 { U64(0,0,0,0,0,0,0,v) }
  fn low(v: U64): Byte { match v { U64(b,c,d,e,f,g,h,j) => j; } }
  fn keepIt[A](index i: U64, v: A): A { v }
  fn minus(p: U64, q: U64): U64 { sub(p,q) }
  fn capture(p: U64): U64 -> U64 { fn(q) { sub(q,p) } }
  fn applyOne(h: U64 -> U64, w: U64): U64 { h(w) }
  fn combine(p: (U64,(U64,U64))): U64 {
    let (u,r) = p; let (v,w) = r; add(sub(u,v),w) }
  fn first(s: Bytes, v: U64): U64 { match s {
    End => v; More(b,t) => sub(wide(b),v); } }
"""
EXTRA = {
"retry": """
  fn retry(s: Bytes, u: U64, v: U64): U64 {
    let w: U64 = match s { End => u; More(b,t) => match t {
      End => v; More(c,r) => sub(wide(c),u); }; };
    match s { End => sub(w,v); More(b,t) => match b {
      0 => first(t,w); _ => sub(w,wide(b)); }; } }
""",
"higher": """
  fn walk(s: Bytes, h: U64 -> U64, v: U64): U64 { match s {
    End => h(v); More(b,t) => walk(t,h,sub(h(v),wide(b))); } }
""",
"alias": """
  data Node { Empty; Link(U64,Node); }
  fn shift(n: Node): Node { match n {
    Empty => Empty; Link(y,t) => Link(add(y,1),shift(t)); } }
  fn peek(n: Node): U64 { match n { Empty => 0; Link(y,t) => y; } }
  type Cell { Nil; Full(U64); }
  fn spin(s: Bytes, c: Cell): Cell { match s { End => c; More(b,t) =>
    match c { Nil => spin(t,Full(1)); Full(y) => spin(t,Full(add(y,wide(b)))); }; } }
  fn alias(s: Bytes, v: U64): U64 { let n = Link(v,Link(1,Empty));
    let m = shift(n); match spin(s,Full(peek(m))) {
      Nil => v; Full(w) => add(w,peek(n)); } }
""",
"table": """
  fn hit(b: Byte): Bit { match b { 0 => 1; _ => 0; } }
  fn seek(s: Bytes, v: U64): U64 { match s { End => v;
    More(b,t) => match hit(b) { 1 => sub(v,7); 0 => seek(t,add(v,1)); }; } }
""",
"poly": """
  fn wrap[A](v: A): A { keepIt[A](0,v) }
  fn poly(s: Bytes, v: U64): U64 {
    first(wrap[Bytes](s),wrap[U64](add(v,wide(wrap[Byte](low(v)))))) }
""",
"inline": "",
"product": "",
"helper": "",
}

def retry(a,u,v):
    if not a:
        return u-v
    w = v if len(a)==1 else a[1]-u
    if a[0]:
        return w-a[0]
    return a[1]-w if len(a)>1 else w

def walk(a,h,v):
    for b in a:
        v = (h(v)-b)&MAX
    return h(v)

def poly(a,v):
    w = v+(v&255)
    return a[0]-w if a else w

def typed(seed,i,kind):
    r = random.Random(f"term/{seed}/{i}")
    x = Term("W","x",lambda a,x:x)
    a = Term("L","a",lambda a,x:a)

    def term(ty,d):
        if ty in "WBL" and (d<=0 or r.randrange(5)==0):
            if ty=="L":
                return a
            if ty=="W" and r.randrange(2):
                return x
            k = r.choice(EDGES+[r.getrandbits(64)]) if ty=="W" else r.randrange(256)
            return Term(ty,str(k),lambda a,x:k)
        fmt,ts,fn = r.choice(RULES[ty])
        return Term(ty,fmt,fn,tuple(term(t,d-1) for t in ts))

    w = term("W",r.randint(2,4))
    if kind in KINDS:
        c = original(seed,i,kind)
        body = c.source.split("use Bytes;",1)[1].rsplit("}",1)[0]
        defs = DEFS + body.replace("fn go(", "fn seedValue(")
        leaf = Term("W","seedValue(a,x)",c.oracle)
        return defs, Term("W","sub({},{})",lambda v,z:v-z,(leaf,w))
    defs = DEFS+EXTRA[kind]
    if kind=="inline":
        depth = r.randint(10,11)
        defs += "  data L { Z; S(L); } fn d0(v: L): L { S(v) }\n"
        for j in range(depth):
            defs += f"  fn d{j+1}(v: L): L {{ d{j}(d{j}(v)) }}\n"
        defs += "  fn down(l: L, v: U64): U64 { match l { Z => v; S(t) => down(t,flipU64(v)); } }\n"
        root = Term("W",f"down(d{depth}(Z),{{}})",int,(w,))
    elif kind=="product":
        root = Term("W","combine({})",RULES["W"][5][2],(term("P",3),))
    elif kind=="higher":
        root = Term("W","walk({},{},{})",walk,(a,term("F",2),w))
    elif kind=="retry":
        other = Term("W","add(x,257)",lambda a,x:x+257)
        root = Term("W","retry({},{},{})",retry,(a,x,other))
        root = Term("W","add({},{})",lambda u,v:u+v,(root,w))
    elif kind=="helper":
        root = Term("W","first(cat({},{}),{})",lambda l,t,v: (l+t)[0]-v if l+t else v,
                    (term("L",2),a,w))
    else:
        fmt,fn = {
            "alias": ("alias",lambda a,v: 2*v+1+sum(a)),
            "table": ("seek",lambda a,v: v+(a.index(0)-7 if 0 in a else len(a))),
            "poly": ("poly",poly),
        }[kind]
        root = Term("W",fmt+"({},{})",fn,(a,w))
    # Preserve dependence on the input even with an all-constant subtree.
    return defs, Term("W","sub({},{})",lambda u,v:u-v,(root,x))

SHAPES = list(EXTRA) + KINDS

def original(seed,i,kind):
    return generate(seed,(i//len(SHAPES))*len(KINDS)+KINDS.index(kind))

def make(seed,i,mix=False):
    kind = SHAPES[i%len(SHAPES)]
    if kind in KINDS and not mix:
        c = original(seed,i,kind)
        return kind,c.source,f"C{c.index}.go",Term("W","",c.oracle)
    defs,t = typed(seed,i,kind)
    return kind,render(defs,t),"Mix.go",t

def render(defs,t):
    return spec_module("Mix", defs+
            "  fn go(a: Bytes, x: U64): U64 { "+t.show()+" }\n")
