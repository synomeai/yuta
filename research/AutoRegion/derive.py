"""Lower checked first-order Machine code. No profiling or example lookup."""
from dataclasses import dataclass
from pathlib import Path

class Unsupported(ValueError):
    pass

@dataclass
class Value:
    name: str
    # Parameter positions and allocation sites reachable through the value.
    deps: set
    # Sites that can supply a freshly built return root on every branch.
    roots: tuple = ()

def union(values):
    return set().union(*(v.deps for v in values))

class Function:
    def __init__(self, compiler, index):
        self.c, self.index = compiler, index
        entry = compiler.table[index]
        if not entry:
            raise Unsupported("non-computational entry")
        self.modes, body, self.contract = entry
        if self.contract is None:
            raise Unsupported(f"no Lean placement contract for f{index}")
        self.args = [Value(f"a{i}", {i}) for i in range(len(self.modes))]
        self.code, self.sites, self.reuse = [], [], []
        self.early = {}
        self.count = 0
        self.field_count = 0
        for m in self.modes:
            if body[0] != "fn":
                raise Unsupported("indirect function")
            body = body[1]
        # Recursive eliminators use a separate cursor for the current subject.
        self.outer = body
        self.rec = body[0] == "elim" and any(map(any,body[1]))
        if self.rec and (body[3][0] != "slot" or body[3][1] >= len(self.args)):
            raise Unsupported("recursion requires a direct parameter")
        env = self.args[::-1] + list(reversed(range(index)))
        result = self.lower(body, env)
        self.escapes = result.deps
        self.keep = sorted(i for i in result.deps if isinstance(i,int))
        self.roots = result.roots
        answer = result.name
        if self.c.tail and self.roots:
            self.code.insert(0,"Node pending;")
            answer = f"build(out, dst, *{answer})"
        self.code.extend([f"Node *answer = {answer};",
                          "released += tmp.count; reset(&tmp);", "return answer;"])

    def fresh(self):
        self.count += 1
        return f"v{self.count}"

    def site(self):
        x = self.fresh()
        self.sites.append(x)
        return x

    def make(self, family, tag, args):
        x = self.site()
        self.c.width = max(self.c.width,len(args))
        fields = ", ".join(v.name for v in args) or "NULL"
        value = f"(Node){{{self.c.family(family)},{tag},{len(args)},{{{fields}}}}}"
        if self.c.tail and self.count in self.contract["roots"]:
            self.code.append(f"pending = {value}; Node *{x} = &pending;")
        else:
            self.code.append(f"Node *{x} = build(A_{x}, D_{x}, {value});")
        return Value(x,union(args)|{x},(x,))

    def call(self, fn, args, direct, ranges=(), start=0):
        if len(fn.args) != len(args):
            raise Unsupported("partial application")
        site = self.site()
        deps = {site} | union(args[i] for i in fn.keep)
        target = "NULL"
        if self.c.optimize and fn.roots:
            for i,(m,arg,literal) in enumerate(zip(fn.modes,args,direct)):
                if m == "once" and literal and i not in fn.keep and arg.roots:
                    # The root is private to this call. Keep the argument in the
                    # result arena too, so no edge from older to younger is needed.
                    target = arg.name
                    deps |= arg.deps
                    self.reuse.append((site,fn.index,i))
                    break
        # A separate short-lived arena only for sites created inside
        # non-retained arguments. Never reset a caller variable or a dst.
        local = [s for i,sites in enumerate(ranges) if i not in fn.keep
                 and args[i].name != target for s in sites if s not in self.early]
        if self.c.optimize and local:
            self.code.insert(start, f"Arena local_{site} = {{0}};")
            self.early.update((s,site) for s in local)
        names = [v.name for v in args]
        if fn.rec:
            names.append(args[::-1][fn.outer[3][1]].name)
        params = ", ".join([f"A_{site}",target]+names)
        self.code.append(f"Node *{site} = f{fn.index}({params});")
        if self.c.optimize and local:
            self.code.append(f"released += local_{site}.count; reset(&local_{site});")
        return Value(site,deps)

    def unpack(self, root, count, deps):
        # Evaluate projections now. A Value must never postpone reading the
        # old box until a nested call, a result initializer or the return.
        fields = []
        for i in range(count):
            self.field_count += 1
            name = f"field{self.field_count}"
            self.code.append(f"Node *const {name} = {root}->field[{i}];")
            fields.append(Value(name,deps))
        return fields

    def lower(self, e, env):
        op = e[0]
        if op == "absent":
            return Value("NULL",set())
        if op == "slot":
            v = env[e[1]]
            if isinstance(v,int):
                return self.call(self.c.function(v),[],[])
            return Value(v.name,v.deps)
        if op == "node":
            return self.make(e[1],e[2],[self.lower(a,env) for a in e[3]])
        if op == "pair":
            return self.make("@",0,[self.lower(a,env) for a in e[1:]])
        if op == "split":
            v = self.lower(e[1],env)
            fields = self.unpack(v.name,2,v.deps)[::-1]
            return self.lower(e[2],fields+env)
        if op == "call":
            head, actual = e,[]
            while head[0] == "call":
                actual.insert(0,head[2])
                head = head[1]
            start = len(self.code)
            args, ranges = [], []
            for x in actual:
                before = len(self.sites)
                args.append(self.lower(x,env))
                ranges.append(self.sites[before:])
            if head[0] == "fn":
                local = env
                for arg in args:
                    if head[0] != "fn":
                        raise Unsupported("higher-order application")
                    local, head = [arg]+local, head[1]
                return self.lower(head,local)
            if head[0] != "slot" or not isinstance(env[head[1]],int):
                raise Unsupported("indirect call")
            return self.call(self.c.function(env[head[1]]),args,
                             [a[0] in ("node","pair") for a in actual],ranges,start)
        if op != "elim":
            raise Unsupported("escaping closure")
        _,routes,arms,subject = e
        if not arms or len(routes)!=len(arms):
            raise Unsupported("empty or malformed elimination")
        rec = e is self.outer and self.rec
        scrut = self.lower(subject,env)
        cursor = "cursor" if rec else scrut.name
        z = self.fresh()
        self.code += [f"Node *{z};",f"switch ({cursor}->tag) {{"]
        results = []
        for j,(bits,body) in enumerate(zip(routes,arms)):
            self.code.append(f"case {j}: {{")
            fields = []
            self.c.width = max(self.c.width,len(bits))
            children = self.unpack(cursor,len(bits),scrut.deps)
            for child,descend in zip(children,bits):
                fields.append(child)
                if descend:
                    if not rec:
                        raise Unsupported("nested recursive elimination")
                    x = self.site()
                    captures = [a.name for a in self.args]
                    # The linear subject has been consumed by the outer match.
                    # Recursive descent needs the saved child, not its parent.
                    subject = len(captures)-1-self.outer[3][1]
                    if self.c.optimize and self.modes[subject] == "once":
                        captures[subject] = "NULL"
                    params = ", ".join([f"A_{x}","NULL"]+captures+[child.name])
                    self.code.append(f"Node *{x} = f{self.index}({params});")
                    # A recursive result might retain any original argument.
                    fields.append(Value(x,{x}|union(self.args)))
            for _ in fields:
                if body[0] != "fn":
                    raise Unsupported("branch is not a lambda spine")
                body = body[1]
            v = self.lower(body,fields[::-1]+env)
            results.append(v)
            self.code += [f"{z} = {v.name}; break;", "}"]
        self.code += ["default: abort();","}"]
        roots = sum((v.roots for v in results),()) if all(v.roots for v in results) else ()
        return Value(z,union(results),roots)

    def validate(self):
        """Compare all choices, including callee and argument for a reused root."""
        def number(x):
            return int(x.removeprefix("v"))

        observed = dict(
            modes=self.modes, keep=self.keep, roots=list(map(number,self.roots)),
            sites=list(map(number,self.sites)),
            output=[number(x) for x in self.sites if x in self.escapes],
            early=sorted([number(x),number(y)] for x,y in self.early.items()),
            reuse=[[number(x),j,i] for x,j,i in self.reuse])
        expected = dict(self.contract)
        expected["early"] = sorted(expected["early"])
        for field,value in observed.items():
            if expected.get(field) != value:
                raise Unsupported(f"f{self.index} {field} disagrees with Lean: "
                                  f"{value} vs {expected.get(field)}")

    def render(self):
        params = ["Arena *out","Node *dst"]+[f"Node *{a.name}" for a in self.args]
        if self.rec:
            params.append("Node *cursor")
        text = "\n".join(self.code)
        import re
        def replace(m):
            kind,site = m.groups()
            if kind == "A":
                if site in self.early:
                    if site in self.escapes:
                        raise Unsupported("temporary escapes call")
                    return "&local_"+self.early[site]
                return "out" if site in self.escapes or not self.c.optimize else "&tmp"
            return "dst" if site in self.roots else "NULL"
        text = re.sub(r"\b([AD])_(v\d+)\b",replace,text)
        return f"static Node *f{self.index}({', '.join(params)}) {{\nArena tmp = {{0}};\n{text}\n}}\n"

class Compiler:
    helpers = ""
    def __init__(self,table,optimize=True,*,tail=False):
        self.tail = tail
        self.table, self.optimize = table,optimize
        self.funcs, self.families = {},{}
        self.width = 1
        self.entry = self.function(len(table)-1)

    def function(self,i):
        if i not in self.funcs:
            self.funcs[i] = Function(self,i)
        return self.funcs[i]

    def family(self,name):
        return self.families.setdefault(name,len(self.families)+1)

    def report(self):
        return {i:dict(modes=f.modes,returns_from=f.keep,
                       temporary=[x for x in f.sites if x not in f.escapes],
                       output=[x for x in f.sites if x in f.escapes],
                       release_after=f.early,reuse=f.reuse) for i,f in self.funcs.items()}

    def render(self):
        if self.optimize:
            for fn in self.funcs.values():
                fn.validate()
        return self.driver()

    def driver(self):
        f = self.entry
        loads = "\n".join(f"Arena in{i} = {{0}}; Node *{v.name} = input(&in{i});"
                          for i,v in enumerate(f.args))
        # Input regions are the harness's property. Drop each independent
        # region before traversal unless a returned value can still use it.
        early, late = [], []
        for i in range(len(f.args)):
            (late if i in f.keep or not self.optimize else early).append(
                f"live += in{i}.count; reset(&in{i});")
        args = [a.name for a in f.args]
        if f.rec:
            args.append(args[::-1][f.outer[3][1]])
        params = ", ".join(["&out","NULL"]+args)
        return (f"#define WIDTH {self.width}\n" + Path(__file__).with_name("arena.h").read_text()
                + self.helpers + "".join(self.funcs[i].render() for i in sorted(self.funcs)) + f"""
int main(void) {{
    unsigned cases;
    if (scanf("%u",&cases)!=1) return 1;
    while (cases--) {{
        Arena out = {{0}};
        {loads}
        allocated = peak = overwritten = released = 0;
        live = 0;  // exclude harness inputs
        Node *result = f{f.index}({params});
        {" ".join(early)}
        show(result);
        printf("|%zu %zu %zu %zu %zu\\n",allocated,overwritten,released,out.count,peak);
        reset(&out);
        assert(live == 0);
        {" ".join(late)}
    }}
}}
""")
