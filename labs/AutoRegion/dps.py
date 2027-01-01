"""One-pass destination passing from checked, erased code and binder modes.
No site numbers, placement contract, or substitutions in generated code."""
from dataclasses import dataclass
from derive import Compiler, Unsupported, union

@dataclass
class Result:
    name: str
    deps: set
    builds: bool = False

class Direct:
    def __init__(self,c,index):
        self.c, self.index = c,index
        entry = c.table[index]
        if not entry:
            raise Unsupported("non-computational entry")
        self.modes, body, _ = entry
        self.args = [Result(f"a{i}",{i}) for i in range(len(self.modes))]
        self.code, self.reuse, self.count = [], [], 0
        for _ in self.args:
            if body[0] != "fn":
                raise Unsupported("indirect function")
            body = body[1]
        self.outer = body
        self.rec = body[0]=="elim" and any(map(any,body[1]))
        if self.rec and (body[3][0]!="slot" or body[3][1]>=len(self.args)):
            raise Unsupported("recursive subject")
        env = self.args[::-1] + list(reversed(range(index)))
        self.pending = False
        self.scoped = (self.rec or self.c.pool) and self.c.scoped and self.c.optimize
        v = self.lower(body,env,"out",True)
        # -1 groups recursive results and optionally local scrutinees. Input
        # dependencies remain conservative even when the result is transient.
        self.keep, self.builds = sorted(v.deps - {-1}), v.builds
        self.group_live = -1 in v.deps
        if self.pending:
            self.code.insert(0,"Node pending;")
            self.code.append("commit: " + self.leave("build(out, dst, pending)"))
        if self.scoped:
            self.code.insert(0,"Arena scratch = {0};")
            self.code.insert(1,"Arena *groupOut = " + ("out;" if self.group_live else "&scratch;"))

    def leave(self,expr):
        if self.scoped:
            return f"return finish(&scratch, {expr});"
        return f"return {expr};"

    def new(self):
        self.count += 1
        return f"t{self.count}"

    def call(self,fn,actual,env,out):
        if len(actual)!=len(fn.args):
            raise Unsupported("partial application")
        dst = next((i for i,x in enumerate(actual) if self.c.optimize and fn.builds and i not in fn.keep
                    and fn.modes[i]=="once" and x[0] in ("node","pair")),None)
        local = [i for i in range(len(actual)) if self.c.optimize and i not in fn.keep and i!=dst]
        if local:
            arena = self.new()
            self.code.append(f"Arena {arena} = {{0}};")
        args = [self.lower(x,env,"&"+arena if i in local else out) for i,x in enumerate(actual)]
        names = [a.name for a in args]
        if dst is not None:
            self.reuse.append((fn.index,dst))
        if fn.rec:
            names.append(names[::-1][fn.outer[3][1]])
        params = [out,"NULL" if dst is None else names[dst]] + names
        z = self.new()
        self.code.append(f"Node *{z} = f{fn.index}({', '.join(params)});")
        if local:
            self.code.append(f"released += {arena}.count; reset(&{arena});")
        return Result(z,union(args[i] for i in fn.keep))

    def subject(self,e,env,out):
        # Never redirect a nested call's already private argument arena.
        if self.c.pool and self.scoped and out=="out" and e[0]!="slot":
            x = self.lower(e,env,"groupOut")
            return Result(x.name,x.deps|{-1})
        return self.lower(e,env,out)

    def lower(self,e,env,out,tail=False):
        op = e[0]
        if op=="absent":
            v = Result("NULL",set())
        elif op=="slot":
            x = env[e[1]]
            v = self.call(self.c.function(x),[],env,out) if isinstance(x,int) else x
        elif op in ("node","pair"):
            k,j,fields = e[1:] if op=="node" else ("@",0,e[1:])
            args = [self.lower(x,env,out) for x in fields]
            self.c.width = max(self.c.width,len(args))
            names = ", ".join(a.name for a in args) or "NULL"
            node = f"(Node){{{self.c.family(k)},{j},{len(args)},{{{names}}}}}"
            if tail:
                self.pending = True
                self.code.append(f"pending = {node}; goto commit;")
                return Result("",union(args),True)
            z = self.new()
            self.code.append(f"Node *{z} = build({out}, NULL, {node});")
            v = Result(z,union(args))
        elif op=="split":
            x = self.subject(e[1],env,out)
            fields = [Result(f"{x.name}->field[{i}]",x.deps) for i in (1,0)]
            return self.lower(e[2],fields+env,out,tail)
        elif op=="call":
            head,actual = e,[]
            while head[0]=="call":
                actual.insert(0,head[2])
                head = head[1]
            if head[0]=="fn":
                local = env
                for arg in actual:
                    if head[0]!="fn":
                        raise Unsupported("higher order")
                    local,head = [self.lower(arg,env,out)]+local,head[1]
                return self.lower(head,local,out,tail)
            if head[0]!="slot" or not isinstance(env[head[1]],int):
                raise Unsupported("indirect call")
            v = self.call(self.c.function(env[head[1]]),actual,env,out)
        elif op=="elim":
            _,routes,arms,subject = e
            if not arms or len(routes)!=len(arms):
                raise Unsupported("invalid arms")
            x = self.subject(subject,env,out)
            cursor = "cursor" if e is self.outer and self.rec else x.name
            z = self.new()
            if not tail:
                self.code.append(f"Node *{z};")
            self.code.append(f"switch ({cursor}->tag) {{")
            results = []
            for j,(bits,b) in enumerate(zip(routes,arms)):
                self.code.append(f"case {j}: {{")
                fields = []
                for i,rec in enumerate(bits):
                    child = f"{cursor}->field[{i}]"
                    fields.append(Result(child,x.deps))
                    if rec:
                        if e is not self.outer:
                            raise Unsupported("nested recursion")
                        a = self.new()
                        params = ["groupOut" if self.scoped else out,"NULL"]+[p.name for p in self.args]+[child]
                        self.code.append(f"Node *{a} = f{self.index}({', '.join(params)});")
                        fields.append(Result(a,union(self.args)|{-1}))
                for _ in fields:
                    if b[0]!="fn":
                        raise Unsupported("arm binders")
                    b = b[1]
                arm = self.lower(b,fields[::-1]+env,out,tail)
                results.append(arm)
                if not tail:
                    self.code.append(f"{z} = {arm.name}; break;")
                self.code.append("}")
            self.code.append("default: abort(); }")
            return Result(z,union(results),all(a.builds for a in results))
        else:
            raise Unsupported("escaping closure")
        if tail:
            self.code.append(self.leave(v.name))
        return v

    def render(self):
        params = ["Arena *out","Node *dst"]+[f"Node *{a.name}" for a in self.args]
        if self.rec:
            params.append("Node *cursor")
        return "\n".join([f"static Node *f{self.index}({', '.join(params)}) {{",*self.code,"}",""])

class DPS(Compiler):
    scoped = False
    pool = False

    def function(self,i):
        if i not in self.funcs:
            self.funcs[i] = Direct(self,i)
        return self.funcs[i]

    def report(self):
        return {i:dict(keep=f.keep,builds=f.builds,reuse=f.reuse,group_live=f.group_live) for i,f in self.funcs.items()}

    def render(self):
        return self.driver()

class Scoped(DPS):
    scoped = True
    helpers = """
static Node *finish(Arena *scratch, Node *answer) {
    released += scratch->count;
    reset(scratch);
    return answer;
}
"""

class Pooled(Scoped):
    pool = True
