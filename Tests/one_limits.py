"""Programs that the single language used to refuse for no good reason, and the
wrong ones next to them. A program is accepted, or refused with this message."""
import concurrent.futures
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"

# Every program that is not a list of modules starts with these.
BASE = """data N { Z; S(N); }
data Never { }
data List[T] { Nil; Cons(T, List[T]); }
data B { T; F; }
fn add(a: N, b: N): N { match a { Z => b; S(k) => S(add(k, b)); } }"""

# Name, program, inputs of a run, and its answer.
ACCEPTED = [
    ('an equation between values with an index: its sides swapped',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } law to0(n: N, r: V(n), s: V(n), e: r == s): s == r { rewrite e; refl } law to1(r: V(Z), s: V(Z), e: r == s): s == r { rewrite e; refl } law to2(n: N, r: V(S(n)), s: V(S(n)), e: r == s): s == r { rewrite e; refl } law from0(n: N, r: V(n), s: V(n), e: r == s): s == r { rewrite <- e; refl } law from1(r: V(Z), s: V(Z), e: r == s): s == r { rewrite <- e; refl } law from2(n: N, r: V(S(n)), s: V(S(n)), e: r == s): s == r { rewrite <- e; refl } law by0(n: N, r: V(n), s: V(n), e: r == s): s == r { match e { refl => refl; } } law by1(r: V(Z), s: V(Z), e: r == s): s == r { match e { refl => refl; } } law by2(n: N, r: V(S(n)), s: V(S(n)), e: r == s): s == r { match e { refl => refl; } } ',
     [], None),
    ('the same beside other values with that index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } law trans(n: N, r: V(n), s: V(n), u: V(n), e: r == s, f: s == u): r == u { rewrite e; f } law cong(n: N, r: V(n), s: V(n), e: r == s, f: V(n) -> V(S(n))): f(r) == f(s) { rewrite e; refl } law cons(n: N, h: N, r: V(n), s: V(n), e: r == s): C(n, h, r) == C(n, h, s) { rewrite e; refl }',
     [], None),
    ('the same for a value to use once',
     'type R(n: N) { Make(n: N): R(n); } law cong(v: R(Z), w: R(Z), e: v == w, f: (once z: R(Z)) -> N): f(v) == f(w) { rewrite e; refl }',
     [], None),
    ('the same with two indices',
     'data M(a: N, b: N) { E: M(Z, Z); C(index a: N, index b: N, t: M(a, b)): M(S(a), b); } law both(a: N, b: N, r: M(S(a), b), s: M(S(a), b), e: r == s, f: M(S(a), b) -> N): (s == r, f(r) == f(s)) { rewrite e; (refl, refl) }',
     [], None),
    ('the same with an unknown type',
     'Spec Q { data N { Z; S(N); } type V(n: N); fn len(once v: V(Z)): N; } Spec M { use Q; law both(r: V(Z), s: V(Z), e: r == s): (s == r, len(r) == len(s)); } Proof ByM : M { use Q; law both(r: V(Z), s: V(Z), e: r == s): (s == r, len(r) == len(s)) { rewrite e; (refl, refl) } }',
     [], None),
    ('a value moved along such an equation, and what it computes to',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data W(n: N, v: V(n)) { K(index n: N, index v: V(n), k: N): W(n, v); } fn move(index n: N, index r: V(n), index s: V(n), e: r == s, w: W(n, s)): W(n, r) { match e { refl => w; } } law still(n: N, v: V(n), k: N): move(n, v, v, refl, K(n, v, k)) == K(n, v, k) { refl } fn number(index n: N, index v: V(n), w: W(n, v)): N { match w { K(m, u, k) => k; } } fn run(k: N): N { number(Z, E, move(Z, E, E, refl, K(Z, E, k))) }',
     ['run', 'S(Z)'], 'S(Z)'),
    ('the same where the type of an index has an index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data W(n: N, v: V(n)) { K(index n: N, index v: V(n), k: N): W(n, v); } data U(n: N, v: V(n), w: W(n, v)) { Mk(index n: N, index v: V(n), index w: W(n, v), k: N): U(n, v, w); } law two(n: N, v: V(n), r: W(n, v), s: W(n, v), e: r == s, f: W(n, v) -> N): (s == r, f(r) == f(s)) { rewrite e; (refl, refl) } law three(n: N, v: V(n), w: W(n, v), r: U(n, v, w), s: U(n, v, w), e: r == s): s == r { match e { refl => refl; } } data X(v: V(S(Z))) { X(index v: V(S(Z)), k: N): X(v); } law known(v: V(S(Z)), r: X(v), s: X(v), e: r == s): s == r { rewrite e; refl }',
     [], None),
    ('the same where an index is a function or a pair',
     'data Q(f: N -> N) { Q(index f: N -> N, k: N): Q(f); } data R(p: (N, N)) { R(index p: (N, N), k: N): R(p); } law one(f: N -> N, r: Q(f), s: Q(f), e: r == s): s == r { rewrite e; refl } law two(p: (N, N), r: R(p), s: R(p), e: r == s): s == r { rewrite e; refl }',
     [], None),
    ('the fields of equal values with an index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data W(n: N, v: V(n)) { K(index n: N, index v: V(n), k: N): W(n, v); } law tail(n: N, h: N, g: N, r: V(n), s: V(n), e: C(n, h, r) == C(n, g, s)): (h == g, r == s) { match e { refl => (refl, refl); } } law deep(n: N, a: N, b: N, c: N, d: N, r: V(n), s: V(n), e: C(S(n), a, C(n, b, r)) == C(S(n), c, C(n, d, s))): (a == c, b == d, r == s) { match e { refl => (refl, refl, refl); } } law last(n: N, v: V(n), a: N, b: N, e: K(n, v, a) == K(n, v, b)): a == b { match e { refl => refl; } }',
     [], None),
    ('the first field of equal values that hide an index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data P { P(n: N, v: V(n)); } law first(n: N, m: N, v: V(n), w: V(m), e: P(n, v) == P(m, w)): n == m { match e { refl => refl; } }',
     [], None),
    ('an index whose type has an index, where nothing else has it',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data W(n: N, v: V(n)) { K(index n: N, index v: V(n), k: N): W(n, v); } fn number(index n: N, index v: V(n), w: W(n, v)): N { match w { K(m, u, k) => k; } } law cong(n: N, v: V(n), r: W(n, v), s: W(n, v), e: r == s): number(n, v, r) == number(n, v, s) { rewrite e; refl }',
     [], None),
    ('what is known before a match',
     'Spec B { data N { Z; S(N); } data C { C(N, N); } data A { No; Yes; } fn from(t: N, m: N): C { match t { Z => C(Z, Z); S(r) => match from(r, m) { C(a, b) => C(Z, S(b)); }; } } fn fits(a: C): A { match a { C(x, y) => match x { Z => Yes; S(k) => No; }; } } law f(t: N, m: N): fits(from(t, m)) == Yes; law g(t: N): fits(from(t, Z)) == Yes; } Proof ByB : B {  law f(t: N, m: N): fits(from(t, m)) == Yes { match t { Z => refl; S(r) => match from(r, m) { C(a, b) => refl; }; } } law g(t: N): fits(from(t, Z)) == Yes { let h = f(t, Z); match t { Z => refl; S(r) => match from(r, Z) { C(a, b) => h; }; } } }',
     [], None),
    ('the same with an argument that changes',
     'Spec B { data N { Z; S(N); } data C { C(N, N); } data A { No; Yes; } fn up(m: N): N { match m { Z => S(Z); S(k) => k; } } fn from(t: N, m: N): C { match t { Z => C(m, Z); S(r) => match from(r, up(m)) { C(a, b) => C(Z, S(b)); }; } } fn goes(m: N, x: N, y: N): A { match x { Z => Yes; S(k) => match m { Z => Yes; S(j) => goes(j, k, y); }; } } fn fits(m: N, a: C): A { match a { C(x, y) => goes(m, x, y); } } law g(t: N, m: N, h: fits(up(m), from(t, up(m))) == Yes): fits(up(m), from(t, up(m))) == Yes; } Proof ByB : B {  law g(t: N, m: N, h: fits(up(m), from(t, up(m))) == Yes): fits(up(m), from(t, up(m))) == Yes { match from(t, up(m)) { C(a, b) => h; } } }',
     [], None),
    ('a part beside its result, of any type',
     'fn rec[A](n: N, z: A, s: (N, A) -> A): A { match n { Z => z; S(k) => s(k, rec[A](k, z, s)); } } fn sum(n: N): N { rec[N](n, Z, fn(k, h) { add(k, h) }) }',
     ['sum', 'S(S(S(Z)))'], 'S(S(S(Z)))'),
    ('two functions, each two steps down',
     'fn ev(n: N): B { match n { Z => T; S(m) => match m { Z => F; S(k) => od(m); }; } } fn od(n: N): B { match n { Z => F; S(m) => match m { Z => T; S(k) => od(k); }; } }',
     ['ev', 'S(S(S(S(S(Z)))))'], 'F'),
    ('a call at any depth',
     'fn f(n: N): N { match n { S(S(S(S(k)))) => add(f(k), f(S(S(S(k))))); _ => S(Z); } }',
     ['f', 'S(S(S(S(S(Z)))))'], 'S(S(S(Z)))'),
    ('a value to use once, passed on unchanged',
     'type R { R(N); } fn f(n: N, r: R): R { match n { Z => r; S(k) => f(k, r); } }',
     [], None),
    ('a deep recursion that returns a resource',
     'type R { R(N); } fn f(n: N, r: R): R { match n { Z => r; S(m) => match m { Z => r; S(k) => f(k, r); }; } }',
     [], None),
    ('clash fn',
     'fn f(a: N, e: Z == S(a)): N { match e { } }',
     [], None),
    ('clash branch',
     'fn pred(a: N, index b: N, e: a == S(b)): N { match a { Z => match e { }; S(k) => k; } }',
     [], None),
    ('never',
     'fn f(x: Never): N { match x { } }',
     [], None),
    ('never generic',
     'fn f[X](x: Never): X { match x { } }',
     [], None),
    ('tail lambda',
     'fn f(a: N): N -> N { fn(x) { match x { Z => a; S(k) => k; } } }',
     [], None),
    ('tail lambda2',
     'fn f(a: N): (N, N) -> N { fn(x, y) { match y { Z => x; S(k) => match x { Z => k; S(j) => a; }; } } }',
     [], None),
    ('map',
     'fn map[T, U](reuse f: (reuse x: T) -> U, x: List[T]): List[U] { match x { Nil => Nil; Cons(a, r) => Cons(f(a), map(f, r)); } } fn g(a: N, l: List[N]): List[N] { map(fn(x) { match x { Z => a; S(k) => k; } }, l) }',
     ['g', 'S(Z)', 'Cons(Z, Cons(S(S(Z)), Nil))'], 'Cons(S(Z), Cons(S(Z), Nil))'),
    ('lambda in pair',
     'fn f(a: N): (N -> N, N) { (fn(x) { match x { Z => a; S(k) => k; } }, a) }',
     [], None),
    ('applied',
     'fn ap(f: N -> N, x: N): N { f(x) } fn g(a: N): N { ap(fn(x) { match x { Z => a; S(k) => k; } }, a) }',
     ['g', 'S(Z)'], 'Z'),
    ('lambda clash',
     'fn f(a: N): (Z == S(a)) -> N { fn(e) { match e { } } }',
     [], None),
    ('type match',
     'fn is(n: N): B { match n { Z => T; S(k) => F; } } law f(n: N): is(n) == match n { Z => T; S(k) => F; } { match n { Z => refl; S(k) => refl; } }',
     [], None),
    ('type match arrow',
     'fn is(n: N): B { match n { Z => T; S(k) => F; } } law f: (n: N) -> is(n) == match n { Z => T; S(k) => F; } { fn(n) { match n { Z => refl; S(k) => refl; } } }',
     [], None),
    ('nested lambda',
     'fn map[T, U](reuse f: (reuse x: T) -> U, x: List[T]): List[U] { match x { Nil => Nil; Cons(a, r) => Cons(f(a), map(f, r)); } } fn g(l: List[N], m: List[N]): List[List[N]] { map(fn(y) { map(fn(x) { match x { Z => y; S(k) => add(k, y); } }, m) }, l) }',
     ['g', 'Cons(Z, Nil)', 'Cons(S(S(Z)), Nil)'], 'Cons(Cons(S(Z), Nil), Nil)'),
    ('law on lambda',
     'fn at(f: N -> N): N { f(Z) } law f(a: N): at(fn(x) { match x { Z => a; S(k) => k; } }) == a { refl }',
     [], None),
    ('law on lambda2',
     'fn map[T, U](reuse f: (reuse x: T) -> U, x: List[T]): List[U] { match x { Nil => Nil; Cons(a, r) => Cons(f(a), map(f, r)); } } law f(a: N, l: List[N]): map[N, N](fn(x) { match x { Z => a; S(k) => k; } }, l) == map[N, N](fn(x) { match x { Z => a; S(k) => k; } }, l) { refl }',
     [], None),
    ('modules 40',
     'Spec M0 { data N { Z; } } Spec M1 { use M0; fn f1(x: N): N { x } } Spec M2 { use M1; fn f2(x: N): N { x } } Spec M3 { use M2; fn f3(x: N): N { x } } Spec M4 { use M3; fn f4(x: N): N { x } } Spec M5 { use M4; fn f5(x: N): N { x } } Spec M6 { use M5; fn f6(x: N): N { x } } Spec M7 { use M6; fn f7(x: N): N { x } } Spec M8 { use M7; fn f8(x: N): N { x } } Spec M9 { use M8; fn f9(x: N): N { x } } Spec M10 { use M9; fn f10(x: N): N { x } } Spec M11 { use M10; fn f11(x: N): N { x } } Spec M12 { use M11; fn f12(x: N): N { x } } Spec M13 { use M12; fn f13(x: N): N { x } } Spec M14 { use M13; fn f14(x: N): N { x } } Spec M15 { use M14; fn f15(x: N): N { x } } Spec M16 { use M15; fn f16(x: N): N { x } } Spec M17 { use M16; fn f17(x: N): N { x } } Spec M18 { use M17; fn f18(x: N): N { x } } Spec M19 { use M18; fn f19(x: N): N { x } } Spec M20 { use M19; fn f20(x: N): N { x } } Spec M21 { use M20; fn f21(x: N): N { x } } Spec M22 { use M21; fn f22(x: N): N { x } } Spec M23 { use M22; fn f23(x: N): N { x } } Spec M24 { use M23; fn f24(x: N): N { x } } Spec M25 { use M24; fn f25(x: N): N { x } } Spec M26 { use M25; fn f26(x: N): N { x } } Spec M27 { use M26; fn f27(x: N): N { x } } Spec M28 { use M27; fn f28(x: N): N { x } } Spec M29 { use M28; fn f29(x: N): N { x } } Spec M30 { use M29; fn f30(x: N): N { x } } Spec M31 { use M30; fn f31(x: N): N { x } } Spec M32 { use M31; fn f32(x: N): N { x } } Spec M33 { use M32; fn f33(x: N): N { x } } Spec M34 { use M33; fn f34(x: N): N { x } } Spec M35 { use M34; fn f35(x: N): N { x } } Spec M36 { use M35; fn f36(x: N): N { x } } Spec M37 { use M36; fn f37(x: N): N { x } } Spec M38 { use M37; fn f38(x: N): N { x } } Spec M39 { use M38; fn f39(x: N): N { x } }',
     [], None),
    ('unicode',
     'data C色 { Cあか; Cあお; } fn 反転(色: C色): C色 { match 色 { Cあか => Cあお; Cあお => Cあか; } }',
     ['反転', 'Cあか'], 'Cあお'),
    ('let _',
     'fn f(a: N): N { let _ = add(a, a); a }',
     ['f', 'Z'], 'Z'),
    ('let _ law',
     'law f(a: N): a == a { let _ = add(a, a); refl }',
     [], None),
    ('match cons',
     'fn h: N { match Cons(S(Z), Nil) { Nil => Z; Cons(a, r) => a; } }',
     ['h'], 'S(Z)'),
    ('nested cons',
     'fn h: List[N] { match Cons(Cons(S(Z), Nil), Nil) { Nil => Nil; Cons(a, r) => a; } }',
     ['h'], 'Cons(S(Z), Nil)'),
    ('let cons',
     'fn h(a: N): List[N] { let x = Cons(a, Nil); x }',
     ['h', 'Z'], 'Cons(Z, Nil)'),
    ('rose',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn size[X](r: Rose[X]): N { match r { Node(n, rs) => S(sizes(rs)); } } fn sizes[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(size(r), sizes(q)); } }',
     [], None),
    ('rose run',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn size[X](r: Rose[X]): N { match r { Node(n, rs) => S(sizes[X](rs)); } } fn sizes[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(size(r), sizes(q)); } } fn g: N { size(Node(Z, Cons(Node(Z, Nil), Nil))) } fn h: N { let r: Rose[B] = Node(T, Nil); add(size(r), sizes[B](Nil)) }',
     ['g'], 'S(S(Z))'),
    ('law',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn size[X](r: Rose[X]): N { match r { Node(n, rs) => S(sizes(rs)); } } fn sizes[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(size(r), sizes(q)); } } fn dep[X](r: Rose[X]): N { match r { Node(n, rs) => S(deps(rs)); } } fn deps[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(dep(r), deps(q)); } } law l1[X](r: Rose[X]): size(r) == dep(r) { match r { Node(n, rs) => rewrite l2(rs); refl; } } law l2[X](rs: List[Rose[X]]): sizes(rs) == deps(rs) { match rs { Nil => refl; Cons(r, q) => rewrite l1(r); rewrite l2(q); refl; } }',
     [], None),
    ('spec generic',
     'Spec Q { data N { Z; O; } data Tr[X] { L(X); K(Tr[X], Tr[X]); } fn ev[X](t: Tr[X]): N; law e1[X](x: X): ev(L(x)) == Z; } Impl I : Q { fn ev[X](t) { match t { L(x) => Z; K(a, b) => od(a); } } fn od[X](t: Tr[X]): N { match t { L(x) => O; K(a, b) => ev(b); } } } Proof P : Q(I) { law e1[X](x) { refl } }',
     [], None),
    ('pairs',
     'fn f(x: List[(N, B)]): N { match x { Nil => Z; Cons((n, b), r) => n; } }',
     ['f', 'Cons((S(Z), T), Nil)'], 'S(Z)'),
    ('sum',
     'fn sum(x: List[(N, N)]): N { match x { Nil => Z; Cons(p, r) => match p { (a, b) => add(a, add(b, sum(r))); }; } }',
     ['sum', 'Cons((S(Z), Z), Cons((Z, S(Z)), Nil))'], 'S(S(Z))'),
    ('triple',
     'fn f(x: List[(N, B, N)]): List[(N, B, N)] { x }',
     ['f', 'Cons((S(Z), T, Z), Nil)'], 'Cons((S(Z), (T, Z)), Nil)'),
    ('fns',
     'fn all(l: List[N -> N], a: N): N { match l { Nil => a; Cons(f, r) => all(r, f(a)); } } fn g: N { all(Cons(fn(x) { S(x) }, Cons(fn(x) { match x { Z => Z; S(k) => k; } }, Nil)), Z) }',
     ['g'], 'Z'),
    ('zip',
     'fn zip[X, Y](a: List[X], b: List[Y]): List[(X, Y)] { match a { Nil => Nil; Cons(x, r) => match b { Nil => Nil; Cons(y, q) => Cons((x, y), zip(r, q)); }; } } fn h: List[(N, B)] { zip(Cons(Z, Nil), Cons(T, Nil)) } fn fst[X, Y](l: List[(X, Y)]): List[X] { match l { Nil => Nil; Cons((x, y), r) => Cons(x, fst(r)); } } fn k: List[N] { fst(h) }',
     ['k'], 'Cons(Z, Nil)'),
    ('id pair',
     'fn id[X](x: X): X { x } fn f(x: (N, B)): (N, B) { id(x) } fn g(x: N -> N): N -> N { id(x) }',
     ['f', '(Z, T)'], '(Z, T)'),
    ('map pair',
     'fn map[T, U](reuse f: (reuse x: T) -> U, x: List[T]): List[U] { match x { Nil => Nil; Cons(a, r) => Cons(f(a), map(f, r)); } } fn sw(l: List[(N, B)]): List[(B, N)] { map(fn(p) { match p { (a, b) => (b, a); } }, l) }',
     ['sw', 'Cons((Z, T), Nil)'], 'Cons((T, Z), Nil)'),
    ('law',
     'fn app[X](a: List[X], b: List[X]): List[X] { match a { Nil => b; Cons(x, r) => Cons(x, app(r, b)); } } law n[X](a: List[X]): app(a, Nil) == a { match a { Nil => refl; Cons(x, r) => rewrite n(r); refl; } } law m(a: List[(N, N)]): app(a, Nil) == a { n(a) }',
     [], None),
    ('curried same',
     'fn f(x: List[(N, N) -> N]): List[N -> (N -> N)] { x }',
     [], None),
    ('explicit usage',
     'fn f(x: List[(reuse a: N) -> N]): List[N -> N] { x }',
     [], None),
    ('type list',
     'type Li[X] { E; A(X, Li[X]); } type C { C; } fn f(x: Li[(C, N)]): Li[(C, N)] { x }',
     ['f', 'A((C, Z), E)'], 'A((C, Z), E)'),
    ('hidden',
     'Spec Q { data N { Z; O; } type State; fn st: State; } Spec L { data List[T] { Nil; Cons(T, List[T]); } type Li[X] { E; A(X, Li[X]); } } Spec U { use Q; use L; fn f(x: Li[(State, N)]): Li[(State, N)] { A((st, Z), x) } }',
     [], None),
    ('hidden filled',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): Li[(State, N)]; } Impl I : Q { data State { X; } fn st { X } fn mk(s) { A((s, Z), E) } } Spec U { use Q; use L; fn f(x: Li[(State, N)]): Li[(State, N)] { A((st, Z), x) } fn g: Li[(State, N)] { f(mk(st)) } }',
     ['g'], 'A((<State>, Z), A((<State>, Z), E))'),
    ('eq pairs',
     'law f(a: List[(N, N)], b: List[(N, N)], e: a == b): b == a { rewrite e; refl }',
     [], None),
    ('rose pair',
     'data P[X, Y] { P(X, Y); } data W { K(List[P[W, N]]); } fn f(w: W): W { w }',
     [], None),
    ('li state data',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): Li[State]; } Impl I : Q { data State { X; } fn st { X } fn mk(s) { A(s, E) } }',
     [], None),
    ('li state type',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): Li[State]; } Impl I : Q { type State { X; } fn st { X } fn mk(s) { A(s, E) } }',
     [], None),
    ('li pair type',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): Li[(State, N)]; } Impl I : Q { type State { X; } fn st { X } fn mk(s) { A((s, Z), E) } }',
     [], None),
    ('pair data',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): (State, N); } Impl I : Q { data State { X; } fn st { X } fn mk(s) { (s, Z) } }',
     [], None),
    ('li pair data',
     'Spec L { type Li[X] { E; A(X, Li[X]); } } Spec Q { use L; data N { Z; O; } type State; fn st: State; fn mk(s: State): Li[(State, N)]; } Impl I : Q { data State { X; } fn st { X } fn mk(s) { A((s, Z), E) } }',
     [], None),
    ('box',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     ['go'], 'O'),
    ('box2',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     ['k', 'C(O)'], 'C(O)'),
    ('box pair',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     ['pr'], '(Z, O)'),
    ('open only',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     [], None),
    ('dup data',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; fn two[X](x: X): (X, X); law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn two[X](x) { (x, x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn t(c: N): (N, N) { two(c) } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     ['t', 'O'], '(O, O)'),
    ('nested box',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; fn b: Box[Box[N]] { wrap(wrap(O)) } fn go: N { open_(open_(b)) } }',
     ['go'], 'O'),
    ('two specs',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec R { use Q; type S; fn s: S; fn g(s: S): N; law l: g(s) == O; } Impl J : R { type S { S(Box[N]); } fn s { S(wrap(O)) } fn g(s) { match s { S(b) => open_(b); } } } Proof K : R(J) { law l { ow(O) } } Spec V { use R; use Q; fn go: N { g(open_(wrap(s))) } }',
     ['go'], 'O'),
    ('explicit',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; fn id[X](x: X): X { x } fn go: N { open_(id[Box[N]](wrap(O))) } fn go2: Box[N] { id(wrap(O)) } law h: id[Box[N]](wrap(O)) == wrap(O); } Proof ByU : U { use Q; law h: id[Box[N]](wrap(O)) == wrap(O) { refl } }',
     ['go'], 'O'),
    ('own list',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; data L[X] { E; A(X, L[X]); } fn go: L[N] { open_(wrap(A(O, E))) } }',
     ['go'], 'A(O, E)'),
    ('clash any',
     'fn f[X](e: Z == S(Z)): X { match e { } }',
     [], None),
    ('clash function',
     'fn f[X](e: Z == S(Z)): X -> X { match e { } }',
     [], None),
    ('clash empty',
     'fn f(x: List[N], e: T == F): (N, Never) { match e { } }',
     [], None),
    ('head',
     'fn some[X](a: List[X]): B { match a { Nil => F; Cons(x, r) => T; } } fn head[X](a: List[X], e: some(a) == T): X { match a { Nil => match e { }; Cons(x, r) => x; } } fn g: N { head(Cons(S(Z), Nil), refl) }',
     ['g'], 'S(Z)'),
    ('mirror',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn app[X](a: List[X], b: List[X]): List[X] { match a { Nil => b; Cons(x, r) => Cons(x, app(r, b)); } } fn mir[X](r: Rose[X]): Rose[X] { match r { Node(n, rs) => Node(n, mirs(rs)); } } fn mirs[X](rs: List[Rose[X]]): List[Rose[X]] { match rs { Nil => Nil; Cons(r, q) => app(mirs(q), Cons(mir(r), Nil)); } } fn g: Rose[B] { mir(Node(T, Cons(Node(F, Nil), Cons(Node(T, Nil), Nil)))) }',
     ['g'], 'Node(T, Cons(Node(T, Nil), Cons(Node(F, Nil), Nil)))'),
    ('mirror law',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn app[X](a: List[X], b: List[X]): List[X] { match a { Nil => b; Cons(x, r) => Cons(x, app(r, b)); } } fn mir[X](r: Rose[X]): Rose[X] { match r { Node(n, rs) => Node(n, mirs(rs)); } } fn mirs[X](rs: List[Rose[X]]): List[Rose[X]] { match rs { Nil => Nil; Cons(r, q) => app(mirs(q), Cons(mir(r), Nil)); } } law t[X](a: Rose[X], b: Rose[X]): mirs(Cons(a, Cons(b, Nil))) == Cons(mir(b), Cons(mir(a), Nil)) { refl }',
     [], None),
    ('one sort',
     'data R { N(B, List[R]); } fn app(a: List[R], b: List[R]): List[R] { match a { Nil => b; Cons(x, r) => Cons(x, app(r, b)); } }',
     [], None),
    ('sort resource',
     'type Rose[X] { Node(X, List2[Rose[X]]); } type List2[X] { E; C(X, List2[X]); } type R { R1(N); } fn root(r: Rose[R], c: R): (R, List2[Rose[R]], R) { match r { Node(n, rs) => (n, rs, c); } } fn g: (R, List2[Rose[R]], R) { root(Node(R1(S(Z)), C(Node(R1(Z), E), E)), R1(Z)) }',
     ['g'], None),
    ('index tail',
     'data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn tail[T](index n: N, v: Vec[T](S(n))): Vec[T](n) { match v { VCons(m, x, r) => r; } } fn g: Vec[N](S(Z)) { tail(S(Z), VCons(S(Z), Z, VCons(Z, S(Z), VNil))) }',
     ['g'], 'VCons(_, S(Z), VNil)'),
    ('index inversion',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law inv(a: N, b: N, h: Le(S(a), S(b))): Le(a, b) { match h { LS(x, y, r) => r; } }',
     [], None),
    ('index impossible',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law no(a: N, h: Le(S(a), Z)): Never { match h { } }',
     [], None),
    ('index beside a value',
     'data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn f(n: N, v: Vec[N](S(n))): (N, Vec[N](n)) { match v { VCons(m, x, r) => (n, r); } }',
     [], None),
    ('index resource',
     'type Wec[T](n: N) { WNil: Wec[T](Z); WCons(index n: N, T, Wec[T](n)): Wec[T](S(n)); } type R { R(N); } fn f(index n: N, v: Wec[R](S(n)), c: R): (R, Wec[R](n), R) { match v { WCons(m, x, r) => (x, r, c); } }',
     [], None),
    ('same functions',
     'fn f(a: N): N { match a { Z => Z; S(k) => S(f(k)); } } fn g(a: N): N { match a { Z => Z; S(k) => S(g(k)); } } law same(a: N): f(a) == g(a) { match a { Z => refl; S(k) => rewrite same(k); refl; } }',
     [], None),
    ('index of one case',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law z(n: N, h: Le(n, Z)): n == Z { match h { LZ(x) => refl; } }',
     [], None),
    ('index of one case, resources',
     'type R { R(N); } type P(a: N, b: N) { PZ(index b: N, R): P(Z, b); PS(index a: N, index b: N, R, P(a, b)): P(S(a), S(b)); } fn z(index n: N, h: P(n, Z), c: R): (R, R) { match h { PZ(x, r) => (r, c); } }',
     [], None),
]

# Name, program, and part of the message.
# What fills `F` refers back to `T`, which has `F[T]` in it.
OPEN_F = """Spec Q { data N { Z; S(N); } data F[A]; data T { L; Nd(F[T]); }
  fn leaf(t: T): N { match t { L => Z; Nd(f) => S(Z); } } fn all(t: T): N; }
"""
ACCEPTED += [
    # 互いに参照する型を同じ実装に置く。抽象のままの場合と同じ計算を確かめる。
    ("a hole filled at the type around it", """Spec Q { data N { Z; S(N); } data F[A]; data T; fn all(t: T): N; }
Impl I : Q { data T { L; Nd(F[T]); } data F[A] { F(A, A); E; }
  fn leaf(t: T): N { match t { L => Z; Nd(f) => S(Z); } }
  fn all(t: T): N { S(leaf(t)) } fn mk: T { Nd(F(L, L)) } }""", ("I.all", "Nd(F(L, L))"), "S(S(Z))"),
    ("a hole without parameters filled so", """Spec Q { data N { Z; S(N); } data X; data P; fn u(p: P): N; }
Impl I : Q { data X { K; Nd(P); } data P { C(X); L; }
  fn u(p: P): N { match p { C(g) => Z; L => S(Z); } } }""", ("I.u", "L"), "S(Z)"),
    ("a function at a larger type once", "fn g[A](n: N, a: A): N { match n { Z => Z; S(k) => h[List[A]](k, Nil); } } fn h[A](n: N, a: A): N { match n { Z => Z; S(k) => h[A](k, a); } }", (), "checked"),
    ("a function at one other type", "fn g[A](n: N, a: A): N { match n { Z => Z; S(k) => g[(N, N)](k, (Z, Z)); } }", (), "checked"),
]

REFUSED = [
    ("a hole changes the meaning of leaf", OPEN_F + "Impl I : Q { data F[A] { F(A, A); E; } fn all(t: T): N { S(leaf(t)) } fn mk: T { Nd(F(L, L)) } }", "Q.leaf has two different meanings"),
    ("a hole changes the meaning of u", "Spec Q { data N { Z; S(N); } data X; data P { C(X); L; } fn u(p: P): N { match p { C(g) => Z; L => S(Z); } } } Impl I : Q { data X { K; Nd(P); } }", "Q.u has two different meanings"),
    ('the fields of equal values with an index say nothing about a third',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } law third(n: N, h: N, r: V(n), s: V(n), u: V(n), e: C(n, h, r) == C(n, h, s)): r == u { match e { refl => refl; } }',
     'the two sides differ'),
    ('the same where the type of an index has an index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data W(n: N, v: V(n)) { K(index n: N, index v: V(n), k: N): W(n, v); } law third(n: N, v: V(n), r: W(n, v), s: W(n, v), u: W(n, v), e: r == s): r == u { rewrite e; refl }',
     'the two sides differ'),
    ('the later field of equal values that hide an index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } data P { P(n: N, v: V(n)); } law second(n: N, v: V(n), w: V(n), e: P(n, v) == P(n, w)): v == w { match e { refl => refl; } }',
     'the two sides differ'),
    ('an equation between values with an index says nothing about a third',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } law third(n: N, r: V(n), s: V(n), u: V(n), e: r == s): r == u { rewrite e; refl }',
     'the two sides differ'),
    ('the same at a known index',
     'data V(n: N) { E: V(Z); C(index n: N, h: N, t: V(n)): V(S(n)); } law third(r: V(S(Z)), s: V(S(Z)), u: V(S(Z)), e: r == s, f: V(S(Z)) -> N): f(r) == f(u) { rewrite e; refl }',
     'the two sides differ'),
    ('no clash',
     'fn f(a: N, e: S(Z) == S(a)): N { match e { } }',
     'no case for refl: S(Z) == S(a) may hold'),
    ('type match wrong',
     'fn is(n: N): B { match n { Z => T; S(k) => F; } } law f(n: N): is(n) == match n { Z => F; S(k) => F; } { match n { Z => refl; S(k) => refl; } }',
     'the two sides differ:'),
    ('clash value',
     'law f(e: Z == S(Z)): (match e { }) == Z { refl }',
     'the two sides differ:'),
    ('match hidden',
     'fn f(a: N): N { match a { } }',
     'this match has no cases'),
    ('modules unseen',
     'Spec M0 { data N { Z; } } Spec M1 { data B { T; } } Spec M2 { use M1; fn f(x: N): N { x } }',
     'unknown type N'),
    ('unicode space',
     'fn f(a: N):\u3000N { a }',
     "unexpected character '\u3000'"),
    ('unicode comb',
     'fn f(á: N): N { Z }',
     "unexpected character '́'"),
    ('unicode type',
     'data 色 { T1; }',
     'type 色 must start with a capital letter'),
    ('let _ res',
     'type C { C; } fn f(c: C): N { let _ = c; Z }',
     "f does not use every value as declared. A 'once' value must be used ex"),
    ('let _ res index',
     'type C { C; } fn f(c: C): N { let index _ = c; Z }',
     "f does not use every value as declared. A 'once' value must be used ex"),
    ('nil',
     'fn h: N { match Nil { Nil => Z; Cons(a, r) => Z; } }',
     "the type of Nil is not clear here; write 'let x: Type = ...'"),
    ('two owners',
     'data A { X; } data D { X; } fn h: N { match X { X => Z; } }',
     "the type of X is not clear here; write 'let x: Type = ...'"),
    ('mixed',
     'fn h: N { match Cons(Z, Cons(T, Nil)) { Nil => Z; Cons(a, r) => a; } }',
     'T is not a constructor of N'),
    ('law wrong',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn size[X](r: Rose[X]): N { match r { Node(n, rs) => S(sizes(rs)); } } fn sizes[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(size(r), sizes(q)); } } fn dep[X](r: Rose[X]): N { match r { Node(n, rs) => S(deps(rs)); } } fn deps[X](rs: List[Rose[X]]): N { match rs { Nil => Z; Cons(r, q) => add(Z, deps(q)); } } law l1[X](r: Rose[X]): size(r) == dep(r) { match r { Node(n, rs) => rewrite l2(rs); refl; } } law l2[X](rs: List[Rose[X]]): sizes(rs) == deps(rs) { match rs { Nil => refl; Cons(r, q) => rewrite l1(r); rewrite l2(q); refl; } }',
     'the two sides differ:'),
    ('swapped',
     'data Ro[X, Y] { No(X, Y, List[Ro[X, Y]]); } fn a[X, Y](r: Ro[X, Y], x: X): X { match r { No(n, m, rs) => b(rs, n); } } fn b[Y, X](rs: List[Ro[X, Y]], x: X): X { match rs { Nil => x; Cons(r, q) => a(r, x); } }',
     'functions that call each other must match values of types that refer t'),
    ('counts',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn size[X](r: Rose[X]): N { match r { Node(n, rs) => S(sizes(rs)); } } fn sizes(rs: List[Rose[N]]): N { match rs { Nil => Z; Cons(r, q) => size(r); } }',
     'sizes and size call each other, so they need the same type parameters'),
    ('no descent',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn a[X](r: Rose[X]): N { match r { Node(n, rs) => b(r); } } fn b[X](r: Rose[X]): N { match r { Node(n, rs) => a(r); } }',
     'b depends on itself'),
    ('once differs',
     'fn f(x: List[(once a: N) -> N]): List[N -> N] { x }',
     'type mismatch:'),
    ('swap comp',
     'fn f(x: List[(N, B)]): List[(B, N)] { x }',
     'type mismatch:'),
    ('resource in data',
     'type C { C; } fn f(x: List[(C, N)]): N { Z }',
     "data List holds a resource; declare it with 'type'"),
    ('once fn in data',
     'fn f(x: List[type N -> N]): N { Z }',
     "data List holds a resource; declare it with 'type'"),
    ('type list dup',
     'type Li[X] { E; A(X, Li[X]); } type C { C; } fn f(x: Li[(C, N)]): (Li[(C, N)], Li[(C, N)]) { (x, x) }',
     "f does not use every value as declared. A 'once' value must be used ex"),
    ('type list drop',
     'type Li[X] { E; A(X, Li[X]); } type C { C; } fn f(x: Li[(C, N)]): N { match x { E => Z; A((c, n), r) => n; } }',
     "f does not use every value as declared. A 'once' value must be used ex"),
    ('self pair',
     'data W { K(List[(W, N)]); }',
     'a field of Cons may hold List itself, but not a function or a pair wit'),
    ('negative',
     'data W { K(List[W -> N]); }',
     'a field of Cons may hold List itself, but not a function or a pair wit'),
    ('dep',
     'data V(n: N) { V: V(Z); } fn f(x: List[(n: N, V(n))]): N { Z }',
     'a type argument cannot depend on the value n'),
    ('grow',
     'data G[X] { G(G[(X, X)]); } fn f(x: G[N]): N { Z }',
     'type G[N] expands without end'),
    ('neg generic',
     'data F[X] { F(X -> N); } data W { K(F[W]); }',
     'a field of F may hold F itself, but not a function or a pair with F in'),
    ('hidden dup',
     'Spec Q { data N { Z; O; } type State; fn st: State; } Impl I : Q { data State { X; } fn st { X } } Spec U { use Q; fn f(x: (State, N)): ((State, N), (State, N)) { (x, x) } }',
     "f does not use every value as declared. A 'once' value must be used ex"),
    ('no filler',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     'I: nothing fills Q.open_'),
    ('bad proof',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); D; } fn wrap[X](x) { B(x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     'no case for D'),
    ('dup only',
     'Spec Q { data N { Z; O; } type Box[X]; fn wrap[X](x: X): Box[X]; fn open_[X](b: Box[X]): X; fn two[X](x: X): (X, X); law ow[X](index x: X): open_(wrap(x)) == x; } Impl I : Q { type Box[X] { B(X); } fn wrap[X](x) { B(x) } fn two[X](x) { (x, x) } fn open_[X](b) { match b { B(x) => x; } } } Proof P : Q(I) { law ow[X](x) { refl } } Spec U { use Q; type C { C(N); } fn t(c: C): (C, C) { two(c) } fn go: N { open_(wrap(O)) } fn k(c: C): C { open_(wrap(c)) } fn pr: (N, N) { open_(wrap((Z, O))) } law h: go == O; } Proof ByU : U { use Q; law h: go == O { ow(O) } }',
     'what fills two does not work at these types'),
    ('clash call',
     'fn f[X](e: Z == S(Z)): X { match e { } } fn g: Never { f(refl) }',
     'the two sides differ'),
    ('open equation',
     'fn f[X](a: N, e: a == S(Z)): X { match e { } }',
     'no case for refl: a == S(Z) may hold'),
    ('head empty',
     'fn some[X](a: List[X]): B { match a { Nil => F; Cons(x, r) => T; } } fn head[X](a: List[X], e: some(a) == T): X { match a { Nil => match e { }; Cons(x, r) => x; } } fn g: Never { head(Nil, refl) }',
     'the two sides differ'),
    ('mirror wrong',
     'data Rose[X] { Node(X, List[Rose[X]]); } fn app[X](a: List[X], b: List[X]): List[X] { match a { Nil => b; Cons(x, r) => Cons(x, app(r, b)); } } fn mir[X](r: Rose[X]): Rose[X] { match r { Node(n, rs) => Node(n, mirs(rs)); } } fn mirs[X](rs: List[Rose[X]]): List[Rose[X]] { match rs { Nil => Nil; Cons(r, q) => app(mirs(q), Cons(mir(r), Nil)); } } law t[X](a: Rose[X], b: Rose[X]): mirs(Cons(a, Cons(b, Nil))) == Cons(mir(a), Cons(mir(b), Nil)) { refl }',
     'the two sides differ'),
    ('sort drop',
     'type Rose[X] { Node(X, List2[Rose[X]]); } type List2[X] { E; C(X, List2[X]); } type R { R1(N); } fn root(r: Rose[R]): R { match r { Node(n, rs) => n; } }',
     'root does not use every value as declared'),
    ('sort outer drop',
     'type Rose[X] { Node(X, List2[Rose[X]]); } type List2[X] { E; C(X, List2[X]); } type R { R1(N); } fn root(r: Rose[R], c: R): (R, List2[Rose[R]]) { match r { Node(n, rs) => (n, rs); } }',
     'root does not use every value as declared'),
    ('sort dup',
     'type Rose[X] { Node(X, List2[Rose[X]]); } type List2[X] { E; C(X, List2[X]); } type R { R1(N); } fn root(r: Rose[R], c: R): (R, List2[Rose[R]], R, R) { match r { Node(n, rs) => (n, rs, c, c); } }',
     'root does not use every value as declared'),
    ('index tail',
     'data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn tail[T](index n: N, v: Vec[T](S(n))): Vec[T](S(n)) { match v { VCons(m, x, r) => r; } }',
     'type mismatch:'),
    ('index missing case',
     'data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn f(index n: N, v: Vec[N](n)): N { match v { VCons(m, x, r) => x; } }',
     'no case for VNil'),
    ('index missing inner case',
     'data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn f(index n: N, v: Vec[N](S(n))): N { match v { VCons(m, x, VCons(k, y, r)) => x; } }',
     'no case for VNil'),
    ('index inversion',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law inv(a: N, b: N, h: Le(S(a), S(b))): Le(b, a) { match h { LS(x, y, r) => r; } }',
     'type mismatch:'),
    ('index possible',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law no(a: N, h: Le(a, Z)): Never { match h { } }',
     'no cases'),
    ('index drop',
     'type Wec[T](n: N) { WNil: Wec[T](Z); WCons(index n: N, T, Wec[T](n)): Wec[T](S(n)); } type R { R(N); } fn f(index n: N, v: Wec[R](S(n))): R { match v { WCons(m, x, r) => x; } }',
     'f does not use every value as declared'),
    ('index twice',
     'type Wec[T](n: N) { WNil: Wec[T](Z); WCons(index n: N, T, Wec[T](n)): Wec[T](S(n)); } type R { R(N); } fn f(index n: N, v: Wec[R](S(n)), c: R): (R, Wec[R](n), R, R) { match v { WCons(m, x, r) => (x, r, c, c); } }',
     'f does not use every value as declared'),
    ('rewrite absent, and the goal stays wrong',
     'law f(a: N, b: N, e: a == a): b == Z { rewrite e; refl }',
     'this rewrite leaves the goal as it is: b == Z'),
    ('index of one case',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law z(n: N, h: Le(n, Z)): n == S(Z) { match h { LZ(x) => refl; } }',
     'the two sides differ:'),
    ('index of another case',
     'data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); } law z(n: N, h: Le(n, S(Z))): n == Z { match h { LZ(x) => refl; } }',
     'no case for LS'),
    ('index of one case, drop',
     'type R { R(N); } type P(a: N, b: N) { PZ(index b: N, R): P(Z, b); PS(index a: N, index b: N, R, P(a, b)): P(S(a), S(b)); } fn z(index n: N, h: P(n, Z), c: R): R { match h { PZ(x, r) => r; } }',
     'z does not use every value as declared'),
    ('index of one case, twice',
     'type R { R(N); } type P(a: N, b: N) { PZ(index b: N, R): P(Z, b); PS(index a: N, index b: N, R, P(a, b)): P(S(a), S(b)); } fn z(index n: N, h: P(n, Z), c: R): (R, R, R) { match h { PZ(x, r) => (r, c, c); } }',
     'z does not use every value as declared'),
    ('a part used once, beside its result',
     'type R { E; C(N, R); } type W { P(R, R); } fn twice(r: R): W { match r { E => P(E, E); C(n, t) => match twice(t) { P(a, b) => P(t, C(n, a)); }; } }',
     'twice does not use every value as declared'),
    ('a deep recursion that goes up',
     'fn f(n: N): N { match n { Z => Z; S(m) => match m { Z => Z; S(k) => f(S(S(k))); }; } }',
     'f may call itself only on a part of the value it matches first'),
    ('a deep recursion on another value',
     'fn f(n: N, b: N): N { match n { Z => Z; S(m) => match b { Z => Z; S(k) => f(k, b); }; } }',
     'f may call itself only on a part of the value it matches first'),
    ('a deep recursion on a value to use once',
     'type R { E; C(N, R); } fn f(r: R): N { match r { E => Z; C(n, t) => match t { E => n; C(m, q) => f(q); }; } }',
     'f may call itself only on a direct part'),
    ('a deep law that is wrong',
     'fn half(n: N): N { match n { Z => Z; S(m) => match m { Z => Z; S(k) => S(half(k)); }; } } law l(n: N): half(n) == n { match n { Z => refl; S(m) => match m { Z => refl; S(k) => { rewrite l(k); refl }; }; } }',
     'the two sides differ'),
]

# UK-H35: found by comparing the source with its own meaning.
NAT = "data N { Z; S(N); }"
ACCEPTED += [
    ("a filler names its type parameters itself",
     f"Spec Q {{ {NAT} data B {{ T; F; }} fn swap[A, C](p: (A, C)): (C, A); }} Impl I : Q {{ fn swap[C, A](p) {{ let (x, y) = p; (y, x) }} }}"
     " Spec U { use Q; fn go(n: N, b: B): (B, N) { swap((n, b)) } }", ["go", "Z", "T"], "(T, Z)"),
    ("a function moves a value with an equation",
     f"Spec U {{ {NAT} data V(N) {{ E: V(Z); C(n: N, V(n)): V(S(n)); }} fn add(a: N, b: N): N {{ match a {{ Z => b; S(k) => S(add(k, b)); }} }}"
     " fn zero(a: N): add(a, Z) == a { match a { Z => refl; S(k) => { rewrite zero(k); refl } } }"
     " fn cut(n: N, v: V(add(n, Z))): V(n) { rewrite <- zero(n); v } }", ["cut", "S(Z)", "C(Z, E)"], "C(Z, E)"),
    ("a function with a value and what holds of it",
     f"Spec U {{ {NAT} fn next(n: N): (m: N, m == S(n)) {{ (S(n), refl) }} fn f(n: N): N {{ let (m, p) = next(n); m }} }}",
     ["f", "Z"], "S(Z)"),
    ("a name for all other cases of a recursion",
     f"Spec U {{ {NAT} fn f(n: N, a: N): N {{ match n {{ S(S(k)) => f(k, a); a => a; }} }} }}", ["f", "S(S(S(Z)))", "Z"], "S(Z)"),
    ("a first arm that takes everything",
     f"Spec U {{ {NAT} fn f(n: N, a: N): N {{ match n {{ _ => a; S(k) => f(k, a); }} }} }}", ["f", "S(Z)", "S(S(Z))"], "S(S(Z))"),
]

A = f"Spec A {{ {NAT} fn one: N {{ S(Z) }} }} Spec B {{ use A; fn one: N {{ Z }} }} "
TWO = "f uses one, which is declared in "
REFUSED += [
    ("a function reads a value off a law",
     f"Spec U {{ {NAT} }} Proof ByU : U {{ law next(n: N): (m: N, m == S(n)) {{ (S(n), refl) }} fn f(n: N): N {{ let (m, p) = next(n); m }} }}",
     "f is a function, but it uses the law next"),
    ("two used modules declare the name", A + "Spec M { use B; use A; fn f: N { one } }", TWO + "A and in B"),
    ("one module is nearer", A + "Spec M { use B; fn f: N { one } }", TWO + "A and in B"),
    ("in the other order", A + "Spec M { use A; use B; fn f: N { one } }", TWO + "A and in B"),
    ("two types", "Spec A { data N { Z; } } Spec B { data N { Z; } } Spec M { use A; use B; fn f(n: N): N { n } }", "f uses N, which is declared in A and in B"),
    ("the function to run", A, "one is declared in A and in B; write A.one", "one"),
    ("a name in the input", A + "Spec M { use A; use B; fn f(n: N): N { n } }", "the input uses one, which is declared in A and in B", "f", "one"),
]
ACCEPTED += [
    ("the name is not used", A + "Spec M { use B; use A; fn f: N { Z } }", ["f"], "Z"),
    ("the module declares it", A + "Spec M { use B; use A; fn one: N { S(S(Z)) } fn f: N { one } }", [], "checked"),
    ("a parameter hides both", A + "Spec M { use B; use A; fn f(one: N): N { one } fn g: (N -> N) { fn(one) { one } } }", ["f", "Z"], "Z"),
    ("run a function by its module", A, ["A.one"], "S(Z)"),
    ("and the other one", A, ["B.one"], "Z"),
    ("one declaration by two ways", A + "Spec C { use A; } Spec D { use A; use C; fn f: N { S(Z) } }", ["f"], "S(Z)"),
    ("an inner parameter has the name of the function",
     f"Spec U {{ {NAT} fn on(g: N -> N): N {{ g(Z) }} fn f(n: N): N {{ on(fn(f) {{ S(f) }}) }} }}", ["f", "Z"], "S(Z)"),
]


# One binder per name in each group, including a whole nested pattern.
REFUSED += [
    ("function arguments", "fn f(a: N, a: N): N { a }", "duplicate binder a"),
    ("type parameters", "fn f[A, A](a: A): A { a }", "duplicate binder A"),
    ("lambda arguments", "fn f: (N, N) -> N { fn(x, x) { x } }", "duplicate binder x"),
    ("arrow arguments", "fn f(g: (a: N, a: N) -> N): N { Z }", "duplicate binder a"),
    ("constructor fields", "data C { C(x: N, x: N); }", "duplicate binder x"),
    ("indices", "data C(x: N, x: N) { }", "duplicate binder x"),
    ("nested pattern", "fn f(ns: List[N]): N { match ns { Cons(x, Cons(x, _)) => x; _ => Z; } }", "duplicate binder x"),
    ("equation and pattern", "fn f(n: N): N { match n as x { S(x) => x; Z => Z; } }", "duplicate binder x"),
    ("let pair", "fn f: N { let (a, a) = (Z, Z); a }", "duplicate binder a"),
    ("run input", "fn f(g: (N, N) -> N): N { g(Z, Z) }", "input:1:7: duplicate binder x, first bound at input:1:4", "f", "fn(x, x) { x }"),
]
ACCEPTED += [
    ("argument shadows function", "fn f(f: N): N { f }", ["f", "S(Z)"], "S(Z)"),
    ("callable shadows function", "fn f(f: N -> N): N { f(Z) }", ["f", "fn(n) { S(n) }"], "S(Z)"),
    ("branch shadows function", "fn f(n: N): N { match n { S(f) => f; Z => Z; } }", ["f", "S(Z)"], "Z"),
    ("module name is not a type", "Spec N { } Spec A { use N; data N { Z; } fn f(x: N): N { x } }", ["f", "Z"], "Z"),
    ("outer scope", "fn f(a: N): N { let a = S(a); a }", ["f", "Z"], "S(Z)"),
    ("separate arms", "data C { L(N); R(N); } fn f(c: C): N { match c { L(x) => x; R(x) => x; } }", ["f", "R(Z)"], "Z"),
    ("anonymous fields and wildcards", "data C { C(N, N); } fn f(c: C): N { match c { C(_, _) => Z; } }", ["f", "C(Z, Z)"], "Z"),
]


ACCEPTED += [
    ('a match on what a function in a type takes',
     'fn at(f: N -> N): N { f(Z) } fn odd(a: N, h: (n: N) -> at(fn(x) { match x { Z => n; S(k) => k; } }) == n): N { a }',
     [], None),
    ('a match on the first of a pair of types',
     'Spec M { data B { No; Yes; } fn same(a: B, b: B): B { match (a, b) { (No, No) => Yes; (Yes, Yes) => Yes; _ => No; } } } Proof ByM : M { law p(a: B): (c: B, c == match same(a, c) { Yes => a; No => c; }) { match a { No => (No, refl); Yes => (Yes, refl); } } }',
     [], None),
    ('the same in an argument',
     'Spec M { data B { No; Yes; } fn same(a: B, b: B): B { match (a, b) { (No, No) => Yes; (Yes, Yes) => Yes; _ => No; } } } Proof ByM : M { law p(f: (c: B, c == match c { Yes => Yes; No => No; }) -> No == No): No == No { refl } }',
     [], None),
]
REFUSED += [
    ('a match on the first of a pair, proved wrongly',
     'Spec M { data B { No; Yes; } fn same(a: B, b: B): B { match (a, b) { (No, No) => Yes; (Yes, Yes) => Yes; _ => No; } } } Proof ByM : M { law p(a: B): (c: B, c == match same(a, c) { Yes => No; No => a; }) { (a, refl) } }',
     'two sides differ'),
]

ACCEPTED += [
    ('unknown types, each over the ones before it',
     'Spec Q { data N { Z; S(N); } data State; data H(s: State); data K(s: State, h: H(s)); fn next(s: State): State; law step(s: State, h: H(s)): H(next(s)); } Spec U { use Q; data W(n: N) { W(n: N, s: State, h: H(s), K(s, h)): W(n); } data V { V(State); L(V); } fn size(v: V): N { match v { V(s) => Z; L(w) => S(size(w)); } } law a(n: N, w: W(n)): (s: State, H(s)); law b(n: N, w: W(n)): (m: N, W(m)); } Proof ByU : U { use Q; law a(n: N, w: W(n)): (s: State, H(s)) { match w { W(m, s, h, k) => (next(s), step(s, h)); } } law b(n: N, w: W(n)): (m: N, W(m)) { match w { W(m, s, h, k) => match m { Z => (n, W(n, s, h, k)); S(i) => (m, w); }; } } }',
     [], None),
]

# `H` and `P[H]` refer to each other, so in the linked world two families of the
# kernel are `P[H]`. Each part is read in its own world, where there is one.
ACCEPTED += [
    ("what fills a hole and a type of the Spec refer to each other",
     'Spec Q { data N { Z; S(N); } data H; fn mk(n: N): H; fn get(h: H): N; law ok(n: N): get(mk(n)) == n; }\nSpec U { use Q; data P[A] { P0; P1(A, P[A]); } fn len[X](p: P[X]): N { match p { P0 => Z; P1(a, r) => S(len(r)); } }\n fn via(n: N): N { get(mk(n)) } fn two: N { len(P1(mk(Z), P1(mk(S(Z)), P0))) } } Spec Facts { use Q; use U; } Proof ByU : Facts { use Q; use U; law t(n: N): via(n) == n { ok(n) } }\nImpl I : Q { use U; data H { K(N, P[H]); } fn mk(n) { K(n, P1(K(n, P0), P0)) } fn get(h) { match h { K(n, p) => n; } } fn inner(h: H): N { match h { K(n, p) => len(p); } } }\nProof W : Q(I) { use U; law ok(n) { refl } }\nSpec C { use U; use Q; fn main: N { via(two) } }',
     ["C.main"], "S(S(Z))"),
]

# A module that fills nothing is checked once, with every hole unknown. A proof
# takes what it uses of it by linking.
ACCEPTED += [
    ("both parts wait for an argument in the same way", 'Spec A { data N { Z; S(N); } fn dec(n: N, m: N): N { match n { Z => m; S(Z) => S(m); S(S(k)) => dec(k, S(m)); } } } Spec Q { use A; fn g(n: N, m: N): N; } Impl I : Q { fn g(n, m) { match n { Z => m; S(Z) => S(m); S(S(k)) => g(k, S(m)); } } }', ["I.g", "S(S(Z))", "Z"], "S(Z)"),
    ("a type uses itself at one type", 'Spec A { data N { Z; S(N); } data E[T] { K(F[N]); M(T); } data F[T] { Q(E[N]); R(T, T); } data G[T] { G(E[F[T]], T); L(G[N]); H; } fn e(d: E[N]): N { match d { K(x) => f(x); M(n) => n; } } fn f(d: F[N]): N { match d { Q(x) => e(x); R(a, b) => b; } } fn go(g: G[(N, N)]): N { match g { G(M(R(a, b)), c) => Z; G(M(Q(x)), c) => e(x); G(K(x), c) => f(x); L(h) => S(S(Z)); H => Z; } } fn gen[X](x: X, d: E[X]): N { match d { K(y) => f(y); M(z) => Z; } } fn us(n: N): N { gen[N](n, K(R(Z, S(n)))) } }', ["go", "G(M(Q(M(S(Z)))),(Z,Z))"], "S(Z)"),
    ("and a list of itself", 'Spec A { data N { Z; } data P[A] { P1(A); } data D[T] { D0; D1(D[N]); D2(P[D[T]]); } fn f(x: D[N]): N { Z } }', [], None),
    ("such a type over a hidden type", 'Spec A { data N { Z; S(N); } data B { X; Y; } data P[A] { P0; P1(A, P[A]); } } Spec Q { use A; data H; } Spec L { use A; use Q; data D[T] { D0; D1(P[H], T); } data E[T, U] { E0; E1(U); E2(D[E[B, B]], P[E[U, N]]); } fn f0(x: D[D[B]]): N { match x { D0 => S(Z); _ => Z; } } fn f1(x: E[H, H]): N { match x { E0 => S(Z); _ => Z; } } fn f2(x: E[(N, N), B]): N { match x { E0 => S(Z); _ => Z; } } fn g[X](x: D[N]): N { match x { D0 => S(Z); _ => Z; } } fn h: N { g[B](D0) } } Impl I : Q { use L; data H { I(N); J(B, N); } }', ["h"], "S(Z)"),
    ("a proof uses a law that was proved from the holes", 'Spec Q { data N { Z; S(N); } data W { W(N, N); } fn start(n: N): W; law starts(n: N): start(n) == W(Z, n); } Spec Uses { use Q; fn left(w: W): N { match w { W(a, b) => a; } } law s(n: N): left(start(n)) == Z; law t(n: N): start(n) == W(Z, n); } Proof ByUses : Uses { use Q; law s(n: N): left(start(n)) == Z { rewrite starts(n); refl } law t(n: N): start(n) == W(Z, n) { starts(n) } } Impl I : Q { fn start(n) { W(Z, n) } } Proof P : Q(I) { law starts(n) { refl } } Spec Again { use Q; use Uses; law again(n: N): start(n) == W(Z, n); } Proof AgainP : Again { use Uses; law again(n) { t(n) } }', [], None),
    ("a proof uses such a law at types of its own", 'Spec Q { data N { Z; S(N); } data W { W(N, N); } data H; type R; fn start(n: N): W; law starts(n: N): start(n) == W(Z, n); } Spec Uses { use Q; data P[A] { P0; P1(A, P[A]); } fn left(w: W): N { match w { W(a, b) => a; } } fn id[X](x: X): X { x } law s[X](x: X, n: N): (left(start(n)), x) == (Z, x); law t[X](p: P[X], n: N): (left(start(n)), p) == (Z, p); } Proof ByUses : Uses { use Q; law s[X](x: X, n: N): (left(start(n)), x) == (Z, x) { rewrite starts(n); refl } law t[X](p: P[X], n: N): (left(start(n)), p) == (Z, p) { s[P[X]](p, n) } } Impl I : Q { data H { H0; H1(N); } type R { R0; } fn start(n) { W(Z, n) } } Proof J : Q(I) { law starts(n) { refl } } Spec Check { use Uses; use Q; } Proof CheckP : Check { use Uses; use Q; data K { K0; K1(H); } data L[A] { L0; L1(A, L[A]); } law a(x: H, n: N): (left(start(n)), x) == (Z, x) { s[H](x, n) } law b(x: R, n: N): (left(start(n)), x) == (Z, x) { s[R](x, n) } law c(p: P[(K, L[H])], n: N): (left(start(n)), p) == (Z, p) { t[(K, L[H])](p, n) } law d[Y](x: Y, n: N): (left(start(n)), x) == (Z, x) { s[Y](x, n) } law e(f: (N) -> K, n: N): (left(start(n)), f) == (Z, f) { d[(N) -> K](f, n) } law g(n: N): id[N](n) == n { refl } }', [], None),
    ("a proof uses types and laws over a hidden type",
     'Spec Q { data N { Z; S(N); } data State; data H(s: State, n: N); fn new: State; fn up(s: State): State; fn get(s: State): N; law h0: H(new, Z); law h1(s: State, n: N, h: H(s, n)): H(up(s), S(n)); law read(s: State, n: N, h: H(s, n)): get(s) == n; }\nSpec U { use Q; data Ops { Nil; Up(Ops); } data Al(s: State, o: Ops) { Al(s: State, o: Ops, H(s, count(o))): Al(s, o); } fn count(o: Ops): N { match o { Nil => Z; Up(p) => S(count(p)); } } fn run(o: Ops): State { match o { Nil => new; Up(p) => up(run(p)); } } law two: get(up(up(new))) == S(S(Z)); } Proof ByU : U { use Q; law al(o: Ops): Al(run(o), o) { match o { Nil => Al(new, Nil, h0); Up(p) => match al(p) { Al(s, q, h) => Al(up(s), Up(q), h1(s, count(q), h)); }; } } law fin(s: State, o: Ops, a: Al(s, o)): get(s) == count(o) { match a { Al(t, q, h) => read(t, count(q), h); } } law all(o: Ops): get(run(o)) == count(o) { fin(run(o), o, al(o)) } law two { all(Up(Up(Nil))) } }\nImpl I : Q { data State { C(N); } data H(s: State, n: N) { K(n: N): H(C(n), n); } fn new { C(Z) } fn up(s) { match s { C(n) => C(S(n)); } } fn get(s) { match s { C(n) => n; } } }\nProof P : Q(I) { law h0 { K(Z) } law h1(s, n, h) { match h { K(m) => K(S(m)); } } law read(s, n, h) { match h { K(m) => refl; } } }\nSpec W { use U; fn go(n: N): N { get(run(Up(Up(Nil)))) } } Proof ByW : W { use U; law g: get(up(up(new))) == S(S(Z)) { two } }',
     ["go", "Z"], "S(S(Z))"),
    ("a part of another Spec uses them as well",
     'Spec Q { data N { Z; S(N); } data State; data H(s: State, n: N); fn new: State; fn up(s: State): State; fn get(s: State): N; law h0: H(new, Z); law h1(s: State, n: N, h: H(s, n)): H(up(s), S(n)); law read(s: State, n: N, h: H(s, n)): get(s) == n; }\nSpec U { use Q; data Ops { Nil; Up(Ops); } data Al(s: State, o: Ops) { Al(s: State, o: Ops, H(s, count(o))): Al(s, o); } fn count(o: Ops): N { match o { Nil => Z; Up(p) => S(count(p)); } } fn run(o: Ops): State { match o { Nil => new; Up(p) => up(run(p)); } } law two: get(up(up(new))) == S(S(Z)); } Proof ByU : U { use Q; law al(o: Ops): Al(run(o), o) { match o { Nil => Al(new, Nil, h0); Up(p) => match al(p) { Al(s, q, h) => Al(up(s), Up(q), h1(s, count(q), h)); }; } } law fin(s: State, o: Ops, a: Al(s, o)): get(s) == count(o) { match a { Al(t, q, h) => read(t, count(q), h); } } law all(o: Ops): get(run(o)) == count(o) { fin(run(o), o, al(o)) } law two { all(Up(Up(Nil))) } }\nImpl I : Q { data State { C(N); } data H(s: State, n: N) { K(n: N): H(C(n), n); } fn new { C(Z) } fn up(s) { match s { C(n) => C(S(n)); } } fn get(s) { match s { C(n) => n; } } }\nProof P : Q(I) { law h0 { K(Z) } law h1(s, n, h) { match h { K(m) => K(S(m)); } } law read(s, n, h) { match h { K(m) => refl; } } }\nSpec R { use Q; fn f(s: State): State; law keep(s: State, n: N, h: H(s, n)): get(f(s)) == S(S(n)); }\nImpl J : R { use U; fn f(s) { up(up(s)) } } Spec V { use Q; law step2(s: State, n: N, h: H(s, n)): get(up(up(s))) == S(S(n)); } Proof ByV : V { use Q; law step2(s: State, n: N, h: H(s, n)): get(up(up(s))) == S(S(n)) { read(up(up(s)), S(S(n)), h1(up(s), S(n), h1(s, n, h))) } } Proof PJ : R(J) { use V; law keep(s, n, h) { step2(s, n, h) } }\nSpec W { use U; fn go(n: N): N { get(run(Up(Up(Nil)))) } } Proof ByW : W { use U; law g: get(up(up(new))) == S(S(Z)) { two } }\nSpec T { use R; use U; fn t: N { get(f(new)) } }',
     ["t"], "S(S(Z))"),
]
REFUSED += [
    ("the proof of a hole goes through another module back to itself", 'Spec Q { data N { Z; S(N); } fn f(n: N): N; law again(n: N): f(n) == Z; } Spec Uses { use Q; law t(n: N): f(n) == Z; } Proof ByUses : Uses { use Q; law t(n: N): f(n) == Z { again(n) } } Impl I : Q { fn f(n) { n } } Proof P : Q(I) { use Uses; law again(n) { t(n) } }', "Specs are filled in a circle"),
    ("a law of a Spec is proved from what fills it",
     'Spec Q { data N { Z; S(N); } data State; data H(s: State, n: N); fn new: State; fn up(s: State): State; fn get(s: State): N; law h0: H(new, Z); law h1(s: State, n: N, h: H(s, n)): H(up(s), S(n)); law read(s: State, n: N, h: H(s, n)): get(s) == n; law one: get(up(new)) == S(Z) { refl } law two: get(up(up(new))) == S(S(Z)); }\nImpl I : Q { data State { C(N); } data H(s: State, n: N) { K(n: N): H(C(n), n); } fn new { C(Z) } fn up(s) { match s { C(n) => C(S(n)); } } fn get(s) { match s { C(n) => n; } } }\nProof P : Q(I) {  law h0 { K(Z) } law h1(s, n, h) { match h { K(m) => K(S(m)); } } law read(s, n, h) { match h { K(m) => refl; } } law two { refl } }',
     "put the proof of one in a Proof"),
    ("a function of a Spec assumes the implementation",
     'Spec Q { data N { Z; S(N); } data State; data H(s: State, n: N); fn new: State; fn up(s: State): State; fn get(s: State): N; law h0: H(new, Z); law h1(s: State, n: N, h: H(s, n)): H(up(s), S(n)); law read(s: State, n: N, h: H(s, n)): get(s) == n; fn one: get(up(new)) == S(Z) { refl } law two: get(up(up(new))) == S(S(Z)); }\nImpl I : Q { data State { C(N); } data H(s: State, n: N) { K(n: N): H(C(n), n); } fn new { C(Z) } fn up(s) { match s { C(n) => C(S(n)); } } fn get(s) { match s { C(n) => n; } } }\nProof P : Q(I) {  law h0 { K(Z) } law h1(s, n, h) { match h { K(m) => K(S(m)); } } law read(s, n, h) { match h { K(m) => refl; } } law two { refl } }',
     "two sides differ"),
]

# Types that refer to each other are listed in one order, whatever each part
# uses first and whatever fills the holes in them.
ACCEPTED += [
    ("two parts use the types of a group in opposite orders", 'Spec Base { data P { P0; P1; } data Q { Q0; Q1; } data D[A,B] { K(D[B,A]); Z; } } Spec S { use Base; fn make(p: P): D[P,Q]; } Impl I : S { fn make(p) { match p { P0 => Z; P1 => K(Z); } } } Spec R { use Base; fn eat(d: D[Q,P]): Q; } Impl J : R { fn eat(d) { match d { Z => Q0; K(e) => Q1; } } } Spec M { use Base; use S; use R; fn all(p: P): Q { match make(p) { Z => Q0; K(e) => eat(K(K(e))); } } fn swap(p: P): Q { eat(K(make(p))) } }', ["M.all", "P1"], 'Q1'),
    ("the types of a group are over a hole", 'Spec Base { data P { P0; P1; } data D[A,B] { K(D[B,A]); Z; } } Spec S { use Base; data T; fn make(p: P): D[T,P]; } Impl I : S { use Base; data N { N0; } data T { T(N); } fn aux(p: P): D[P,T] { match p { P0 => Z; P1 => K(Z); } } fn make(p) { K(aux(p)) } } Spec M { use Base; use S; fn dm(d: D[P,T]): P { match d { Z => P0; K(e) => P1; } } fn all(p: P): P { dm(K(make(p))) } }', ["M.all", "P1"], 'P1'),
    ("a group is listed otherwise inside another type", 'Spec Base { data P { P0; P1; } data Q { Q0; Q1; } data E[C,X,B] { Ek0(E[C,B,X]); Ez; } data F[C,X,B] { Fk1(E[C,B,X], E[X,C,B]); Fz; Fk0(E[B,X,C]); } } Spec S { use Base; data T; fn t: T; fn make: F[Q,T,P]; fn eat(d: F[Q,T,P]): P; } Impl Z1 : S { use Base; data T { T(P); } fn t { T(P0) } fn make { Fz } fn eat(d) { match d { Fz => P1; _ => P0; } } } Spec V { use Base; data U; fn mak: F[P,U,Q]; fn eet(d: F[P,U,Q]): P; } Impl Y2 : V { use Base; data U { U0; } fn mak { Fz } fn eet(d) { match d { Fz => P1; _ => P0; } } } Spec M { use Base; use S; use V; fn one: P { eat(make) } fn two: P { eet(mak) } }', ["M.one"], 'P1'),
    ("and the other hole", 'Spec Base { data P { P0; P1; } data Q { Q0; Q1; } data E[C,X,B] { Ek0(E[C,B,X]); Ez; } data F[C,X,B] { Fk1(E[C,B,X], E[X,C,B]); Fz; Fk0(E[B,X,C]); } } Spec S { use Base; data T; fn t: T; fn make: F[Q,T,P]; fn eat(d: F[Q,T,P]): P; } Impl Z1 : S { use Base; data T { T(P); } fn t { T(P0) } fn make { Fz } fn eat(d) { match d { Fz => P1; _ => P0; } } } Spec V { use Base; data U; fn mak: F[P,U,Q]; fn eet(d: F[P,U,Q]): P; } Impl Y2 : V { use Base; data U { U0; } fn mak { Fz } fn eet(d) { match d { Fz => P1; _ => P0; } } } Spec M { use Base; use S; use V; fn one: P { eat(make) } fn two: P { eet(mak) } }', ["M.two"], 'P1'),
    ("a group has fewer types when two arguments are the same hole", 'Spec Base { data P { P0; P1; } data D[C,A] { Dz; Dk0(F[A,C]); } data F[C,A] { Fk0(D[A,C]); Fk1(D[C,A], A); Fz; } } Spec V { use Base; data U; fn mak: D[U,U]; fn eet(d: D[U,U]): P; } Impl Y : V { use Base; data U { U0; } fn mak { Dz } fn eet(d) { match d { Dz => P1; _ => P0; } } } Spec M { use Base; use V; fn one: P { eet(mak) } }', ["M.one"], 'P1'),
]
REFUSED += [
    ("the types of a group stay different", 'Spec Base { data P { P0; P1; } data Q { Q0; } data D[A,B] { K(D[B,A]); Z; } fn f(d: D[P,Q]): P { P0 } fn g(d: D[Q,P]): P { f(d) } }', "expected"),
]


# An equation has one case, `refl`, or none. What it says is used in the case.
ACCEPTED += [
    ("equation: cycle under S",
     "Spec M { data N { Z; S(N); } fn test(f:N -> N,a:N,b:N,c:N,e0:a == f(c),e1:c == f(a),e2:S(f(c)) == S(f(f(Z)))):N { "
     "match e1 { refl => match e0 { refl => match e2 { refl => match c { Z => c; S(t) => t; }; }; }; } } "
     "fn flip(x:N):N { match x { Z => S(Z); S(y) => Z; } } fn run:N { test(flip,Z,Z,S(Z),refl,refl,refl) } }",
     ["run"], "Z"),
    ("equation: coincident arguments of f",
     "Spec M { data N { Z; S(N); } fn test(f:N -> N,a:N,b:N,c:N,e0:a == a,e1:c == f(f(f(b))),e2:f(f(Z)) == a,e3:S(b) == S(a)):N { "
     "match e0 { refl => match e1 { refl => match e2 { refl => match e3 { refl => match b { Z => c; S(t) => t; }; }; }; }; } } "
     "fn flip(x:N):N { match x { Z => S(Z); S(y) => Z; } } fn run:N { test(flip,Z,Z,S(Z),refl,refl,refl,refl) } }",
     ["run"], "S(Z)"),
    ("equation: two paths to c",
     "Spec M { data N { Z; S(N); } fn test(f:N -> N,a:N,b:N,c:N,e0:a == f(c),e1:c == f(a),e2:f(f(f(Z))) == c,e3:a == f(f(Z))):N { "
     "match e1 { refl => match e0 { refl => match e2 { refl => match e3 { refl => match c { Z => c; S(t) => t; }; }; }; }; } } "
     "fn flip(x:N):N { match x { Z => S(Z); S(y) => Z; } } fn run:N { test(flip,Z,Z,S(Z),refl,refl,refl,refl) } }",
     ["run"], "Z"),
    ("equation: a call becomes a subterm of its result",
     "fn test(f:N -> N,a:N,e:f(a) == S(f(f(Z)))):N { match e { refl => match a { Z => Z; S(k) => Z; }; } } "
     "fn flip(n:N):N { match n { Z => S(Z); S(k) => Z; } } fn run:N { test(flip,Z,refl) }",
     ["run"], "Z"),
    ("equation: two copies of the same call",
     "Spec M { data N { Z; F(N,N); } fn test(f:N -> N,a:N,e:f(a) == F(f(f(Z)),f(f(Z)))):N { "
     "match e { refl => match a { Z => Z; F(l,r) => Z; }; } } "
     "fn flip(n:N):N { match n { Z => F(Z,Z); F(l,r) => Z; } } fn run:N { test(flip,Z,refl) } }",
     ["run"], "Z"),
    ("equation: a self equation rules out Z and identifies the field of S",
     "fn test(f:N -> N,c:N,e:S(f(c)) == c):N { match e { refl => match S(f(c)) { Z => c; S(t) => t; }; } } "
     "fn flip(n:N):N { match n { Z => S(Z); S(k) => Z; } } fn run:N { test(flip,S(Z),refl) }",
     ["run"], "Z"),
    ("equation: refl fn vec",
     "data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn f(index a: N, index b: N, e: S(a) == S(b), v: Vec[N](a)): Vec[N](b) { match e { refl => v; } }",
     [], "checked"),
    ("equation: two args",
     "law f(a: N, b: N, c: N, d: N, e: (a == b, c == d)): add(a, c) == add(b, d) { match e { (refl, refl) => refl; } }",
     [], "checked"),
    ("equation: nested clash",
     "fn f(a: N, e: S(S(a)) == S(Z)): N { match e { } }",
     [], "checked"),
    ("equation: call bind",
     "law f(a: N, b: N, c: N, e: add(a, b) == c): S(add(a, b)) == S(c) { match e { refl => refl; } }",
     [], "checked"),
    ("equation: resource moves",
     "type R(n: N) { E: R(Z); C(index n: N, R(n)): R(S(n)); } fn f(index a: N, index b: N, e: S(a) == S(b), r: R(a)): R(b) { match e { refl => r; } }",
     [], "checked"),
    ("equation: list",
     "law f(a: N, b: N, r: List[N], s: List[N], e: Cons(a, r) == Cons(b, s)): (a == b, r == s) { match e { refl => (refl, refl); } }",
     [], "checked"),
    ("equation: as name",
     "law f(a: N, b: N, e: a == b): S(a) == S(b) { match e as d { refl => refl; } }",
     [], "checked"),
    ("equation: generic list",
     "law f[A](reuse a: A, reuse b: A, e: Cons(a, Nil) == Cons(b, Nil)): a == b { match e { refl => refl; } }",
     [], "checked"),
    ("equation: two calls",
     "law f(a: N, b: N, e: add(a, b) == add(b, a)): S(add(a, b)) == S(add(b, a)) { match e { refl => refl; } }",
     [], "checked"),
    ("equation: to call",
     "data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } fn l(a: N): add(a, Z) == a { match a { Z => refl; S(k) => match l(k) { refl => refl; }; } } fn f(a: N, v: Vec[N](a)): Vec[N](add(a, Z)) { match l(a) { refl => v; } } fn g: Vec[N](S(Z)) { f(S(Z), VCons(Z, Z, VNil)) }",
     ["g"], "VCons(_, Z, VNil)"),
    ("equation: comm",
     "law z(a: N): add(a, Z) == a { match a { Z => refl; S(k) => match z(k) { refl => refl; }; } } law s(a: N, b: N): add(a, S(b)) == S(add(a, b)) { match a { Z => refl; S(k) => match s(k, b) { refl => refl; }; } } law comm(a: N, b: N): add(a, b) == add(b, a) { match a { Z => match z(b) { refl => refl; }; S(k) => match (comm(k, b), s(b, k)) { (refl, refl) => refl; }; } }",
     [], "checked"),
    ("equation: cyc part",
     "law f(a: N, b: N, r: List[N], s: List[N], e: Cons(a, Cons(b, r)) == Cons(S(a), Cons(Z, s))): b == Z { match e { refl => refl; } }",
     [], "checked"),
    ("equation: endless by hand",
     "law endless(x: N, e: x == S(x)): Never { match x { Z => match e { }; S(k) => endless(k, match e { refl => refl; }); } }",
     [], "checked"),
    ("equation: endless two",
     "law endless(x: N, e: x == S(S(x))): Never { match x { Z => match e { }; S(k) => endless(k, match e { refl => refl; }); } }",
     [], "checked"),
    ("equation: value kept",
     "fn f(a: N, index b: N, e: S(a) == S(b)): (x: N, x == b) { (a, match e { refl => refl; }) }",
     [], "checked"),
    ("equation: two once match",
     "type R { E; } type Q { K(R); } fn f(a: R, b: R, e: K(a) == K(b)): (x: R, (y: R, x == y)) { (a, (b, match e { refl => refl; })) }",
     [], "checked"),
    ("equation: sum",
     "law f(a: N, b: N, e: S(a) == S(b)): add(a, a) == add(b, b) { match e { refl => refl; } }",
     [], "checked"),
    ("equation: named hyp",
     "law f(a: N, b: N, e: S(a) == S(b), h: add(a, Z) == Z): add(b, Z) == Z { match e { refl => h; } }",
     [], "checked"),
    ("equation: named both",
     "law f(a: N, b: N, e: S(a) == S(b), h: add(a, Z) == S(Z)): (add(b, Z) == add(a, Z), add(a, a) == add(b, a)) { match e { refl => (refl, refl); } }",
     [], "checked"),
    ("equation: named rewrite after",
     "law f(a: N, b: N, e: S(a) == S(b), h: add(a, a) == Z): S(add(b, b)) == S(Z) { match e { refl => rewrite h; refl; } }",
     [], "checked"),
    ("equation: a type about a value that cannot be", "law f(e: Z == S(Z), n: N): (match e { }) == n { match e { } }", [], "checked"),
]
REFUSED += [
    ("equation: says less", "law f(a: N, b: N, e: add(a, b) == add(b, a)): a == b { match e { refl => refl; } }", "the two sides differ:"),
    ("equation: a value in itself is not refused by itself", "law f(a: N, e: a == S(a)): Z == S(Z) { match e { } }", "no case for refl: a == S(a) may hold"),
    ("equation: another case", "law f(a: N, b: N, e: a == b): a == b { match e { Z => refl; } }", "its only case is refl"),
]

# `refl` cannot name anything else.
REFUSED += [(f"{x} as {where}", program.replace("X", x), "refl is not a constructor of N" if "pattern" in where or where == "a variable" else f"{x} has a meaning of its own; choose another name")
            for x in ("refl",) for where, program in [
    ("a function", "fn X(n: N): N { n }"),
    ("a law", "law X(n: N): n == n { refl }"),
    ("a parameter", "fn f(X: N): N { Z }"),
    ("a parameter without a type", "Spec Q { data N { Z; } fn f(n: N): N; } Impl I : Q { fn f(X) { Z } }"),
    ("a type parameter", "fn f[X](n: N): N { n }"),
    ("a variable", "fn f(n: N): N { let X = n; n }"),
    ("a part of a pattern", "fn f(n: N): N { match n { Z => Z; S(X) => Z; } }"),
    ("the equation of a match", "fn f(n: N): N { match n as X { _ => Z; } }"),
    ("a parameter of fn", "fn at(f: N -> N): N { f(Z) } fn f: N { at(fn(X: N) { Z }) }"),
    ("the first part of a pair type", "fn f(p: (X: N, Z == Z)): N { Z }"),
    ("a field", "data D { D(X: N); }"),
]]


ACCEPTED += [("a later part that no case asks for", "data P { P(B, B); } data Q { Q(P, P); } fn f(x: Q): N { match x { Q(P(T, T), P(T, T)) => Z; Q(P(F, T), P(T, T)) => S(Z); _ => S(S(Z)); } }",
    ["f", "Q(P(F, T), P(T, F))"], "S(S(Z))")]

# Constructors as functions, and numbers. The types decide what is meant.
SHORT = """Spec M { data Bit { 0; 1; } data Byte { B(Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit) = 0; } data N { 0; S(N) = 1; }
data D { 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; } data Two { Two(D, D) = 0; } data U64 { U64(Byte, Byte, Byte, Byte, Byte, Byte, Byte, Byte) = 0; }
data Bin { 0; More(Bin, Bit) = 1; } data Hour { 0; 1; 2; } data Time { Time(Hour, Byte) = 0; } data Day { Mon; Tue; } data Pair { Pair(Byte, Byte); }
data L[A] { Nil; Cons(A, L[A]); } type U { U(N); } type P { P(U, U); }
fn map[A, B](f: A -> B, l: L[A]): L[B] { match l { Nil => Nil; Cons(x, r) => Cons(f(x), map(f, r)); } } fn id[A](x: A): A { x }
} Proof Short : M { %s }"""
ACCEPTED += [(name, SHORT % program, run, says) for name, program, run, says in [
    ("what to do with a reply, by cases", "data W { W(N -> N); } fn get(t: W, n: N): N { match t { W(f) => f(n); } } fn ask(q: N, k: N -> W): W { W(fn(h) { match h { 0 => q; S(r) => get(k(r), r); } }) } fn one(r: N): W { W(fn(h) { r }) } fn say(b: N): W { ask(b, fn(r) { match r { 0 => one(1); _ => one(2); } }) } fn f(n: N): N { get(say(7), n) }", ["f", "2"], "2"),
    ("a constructor as an argument", "fn f(l: L[N]): L[N] { map(S, l) }", ["f", "Cons(3, Cons(0, Nil))"], "Cons(4, Cons(1, Nil))"),
    ("its type is known without a goal", "fn f(l: L[N]): L[N] { let r = map(S, l); r }", [], None),
    ("a constructor with some of its fields", "fn f: L[N] -> L[N] { Cons(3) } fn g(l: L[N]): L[N] { f(l) }", ["g", "Nil"], "Cons(3, Nil)"),
    ("a constructor of one type inside another", "fn f(l: L[N]): L[L[N] -> L[N]] { map(Cons, l) }", [], None),
    ("a constructor is the function that builds it", "fn s(n: N): N { S(n) } law a: S == s { refl } law b: s == S { refl }", [], None),
    ("a generic function by its name", "fn f(l: L[N]): L[N] { map(id, l) }", ["f", "Cons(3, Nil)"], "Cons(3, Nil)"),
    ("a constructor that takes resources", "fn k(f: U -> type U -> P, x: U, y: U): P { f(x)(y) } fn f(x: U, y: U): P { k(P, x, y) }", ["f", "U(3)", "U(4)"], "P(U(3), U(4))"),
    ("a field that later types mention", "data V(n: N) { E: V(0); C(n: N, v: V(n)): V(S(n)); } fn f: (n: N) -> V(n) -> V(S(n)) { C } fn g: V(1) -> V(2) { C(1) }", [], None),
    ("the digits of a number", "law a: 250 == B(1, 1, 1, 1, 1, 0, 1, 0) { refl } law b: 255 == B(1, 1, 1, 1, 1, 1, 1, 1) { refl } law c: 42 == Two(4, 2) { refl }", [], None),
    ("one number at several types", "fn a: Bit { 1 } fn b: Byte { 1 } fn c: N { 1 } fn d: D { 1 } fn e: Two { 1 } law f: c == S(0) { refl } law g: b == B(0, 0, 0, 0, 0, 0, 0, 1) { refl }", [], None),
    ("numbers in patterns", "fn f(b: Byte): N { match b { 250 => 1; 0 => 2; _ => 3; } } law a: f(250) == 1 { refl } law b: f(0) == 2 { refl } law c: f(251) == 3 { refl }", [], None),
    ("a large number in a pattern", "fn f(x: U64): N { match x { 18446744073709551615 => 1; 7 => 2; _ => 3; } } law a: f(7) == 2 { refl } law b: f(8) == 3 { refl }", ["f", "18446744073709551615"], "1"),
    ("steps in a pattern", "fn f(n: N): N { match n { 2 => 7; _ => n; } }", ["f", "2"], "7"),
    ("digits that have digits", "fn f: U64 { 18446744073709551615 } law a: 258 == U64(0, 0, 0, 0, 0, 0, 1, 2) { refl } fn id64(x: U64): U64 { x }", ["id64", "1234567890123456789"], "1234567890123456789"),
    ("digits of different types", "law a: 600 == Time(2, 88) { refl }", [], None),
    ("numbers without an end", "law a: 5 == More(More(0, 1), 0) { refl } fn f(x: Bin): Bin { x }", ["f", "1000000"], "1000000"),
    ("a constructor named by a number", "data M { 0; 1(M); } fn f(m: M): M { match m { 0 => 3; 1(k) => k; } } fn two: M { 1(1(0)) } law a: two == 2 { refl }", ["f", "0"], "3"),
    ("names beside numbers", "data M { Z = 0; Next(M) = 1; } fn f(m: M): M { Next(m) }", ["f", "Next(Z)"], "2"),
    ("a pair is shown as a pair", "fn f(x: Pair): Pair { x }", ["f", "Pair(1, 255)"], "Pair(1, 255)"),
    ("a number in the type of a law", "law a(n: N, h: n == 3): S(n) == 4 { rewrite h; refl }", [], None),
]]
REFUSED += [(name, SHORT % program, reason) for name, program, reason in [
    ("another number", "law a: 250 == B(1, 1, 1, 1, 1, 0, 1, 1) { refl }", "the two sides differ"),
    ("a number too large", "fn f: Byte { 256 }", "256 does not fit in Byte, which ends at 255"),
    ("a number too large in a pattern", "fn f(b: Byte): N { match b { 256 => 1; _ => 0; } }", "256 does not fit in Byte"),
    ("a type whose constructors only have an order", "fn f: Day { 1 }", "Day has no numbers"),
    ("a pair of numbers", "fn f: Pair { 257 }", "Pair has no numbers"),
    ("a number too large for digits that have digits", "fn f: U64 { 18446744073709551616 }", "ends at 18446744073709551615"),
    ("numbers with a gap", "data G { 0; X(Bit) = 2; } fn f: G { 2 }", "G has no numbers"),
    ("numbers twice", "data G { 0; 1; X(Bit) = 1; } fn f: G { 2 }", "G has no numbers"),
    ("a digit that is itself", "data W { W(W) = 0; } fn f: W { 2 }", "W has no numbers"),
    ("two digits that are each other", "data V { V(W); } data W { W(V) = 0; } fn f: W { 2 }", "W has no numbers"),
    ("a lower digit without an end", "data W { W(N, N) = 0; } fn f: W { 2 }", "W has no numbers"),
    ("two numbers that are only a pair", "fn f: P2 { 257 } data P2 { P2(Byte, Byte); }", "P2 has no numbers"),
    ("a number that says another", "data G { 0; 1 = 5; }", "is already its number"),
    ("a digit too large", "fn f: Bit { 2 }", "2 does not fit in Bit, which ends at 1"),
    ("a number without a type", "fn f: N { let x = 7; x }", "the type of the number 7 is not clear here"),
    ("a number of a type that is not known", "fn f[A](x: A): A { 7 }", "not public here"),
    ("too many steps", "fn f: N { 1001 }", "too many steps"),
    ("zeros in front", "fn f: N { 007 }", "write 7 without zeros in front"),
    ("a number as a variable", "fn f(7: N): N { 7 }", "expected a name"),
    ("a constructor of another type", "fn f(l: L[N]): L[N] { map(Cons, l) }", "is not a constructor of N"),
    ("a constructor with too few fields", "fn f: L[N] { Cons(3) }", "Cons takes 2 fields, but 1 were given"),
    ("a constructor for a function of more", "fn f: N -> N -> N { S }", "S takes 1 fields"),
    ("the wrong type argument", "fn f(l: L[N]): L[N] { Cons[Bit](3, l) }", "does not build L[N]"),
    ("a resource behind a function to use again", "fn f(x: U): U -> P { P(x) }", "does not use every value as declared"),
    ("a resource in two functions", "fn f(x: U): (type U -> P, type U -> P) { (P(x), P(x)) }", "does not use every value as declared"),
]]


# Lexicographic recursion. A later decrease requires an unchanged prefix.
LEX = (ROOT / "Examples/Lex.yuta").read_text()
LINEAR = (ROOT / "Examples/LinearMerge.yuta").read_text()
INDEXED = """data V(n: N) { E: V(Z); C(index m: N, V(m)): V(S(m)); }
fn f(index n: N, x: V(n), b: N): N {
  match x { E => b; C(m, r) => match b { Z => f(m, r, S(Z)); S(k) => f(S(m), C(m, r), k); }; }
}"""
MUTUAL = """fn f(a: N, b: N): N {
  match a { Z => b; S(j) => match b { Z => g(j, S(Z)); S(k) => f(S(j), k); }; }
}
fn g(a: N, b: N): N { match a { Z => b; S(j) => f(j, b); } }"""
INDUCTION = """fn f(a: N, b: N): N {
  match a { Z => Z; S(j) => match b { Z => f(j, S(Z)); S(k) => f(S(j), k); }; }
}
law l(a: N, b: N): f(a, b) == Z {
  match a { Z => refl; S(j) => match b { Z => l(j, S(Z)); S(k) => l(S(j), k); }; }
}"""
# Some constructors of the second argument do not have the indices of the case.
IMPOSSIBLE = """data Log { Begin; Put(Log); Drop(Log); }
data H(c: N, l: Log) {
  Fresh(index c: N): H(c, Begin);
  AfterPut(index c: N, index l: Log, H(c, l)): H(S(c), Put(l));
  AfterDrop(index c: N, index l: Log, H(c, l)): H(c, Drop(l));
}
fn puts(l: Log): N { match l { Begin => Z; Put(m) => S(puts(m)); Drop(m) => puts(m); } }
fn all(l: Log): N { match l { Begin => Z; Put(m) => S(all(m)); Drop(m) => all(m); } }
law same(index c: N, l: Log, h: H(c, l)): puts(l) == all(l) {
  match l {
    Begin => match h { Fresh(d) => refl; };
    Put(n) => match h { AfterPut(d, m, g) => rewrite same(d, m, g); refl; };
    Drop(n) => match h { AfterDrop(d, m, g) => same(d, m, g); };
  }
}"""
IMPOSSIBLE_INNER = """data W(n: N) { A(N): W(Z); B(W(Z)): W(Z); D(index m: N, W(m)): W(S(m)); }
fn f(n: N, w: W(n)): N {
  match n { Z => match w { A(k) => k; B(u) => S(f(Z, u)); }; S(j) => match w { D(m, u) => Z; }; }
}"""
ACCEPTED += [
    ("impossible cases of a second argument", IMPOSSIBLE, [], None),
    ("impossible cases of an inner recursion", IMPOSSIBLE_INNER, ["f", "Z", "B(B(A(S(Z))))"], "S(S(S(Z)))"),
    ("Ackermann", LEX, ["ack", "2", "1"], "5"),
    ("merge", LEX, ["merge", "Cons(1, Nil)", "Cons(0, Nil)"], "Cons(0, Cons(1, Nil))"),
    ("linear merge by request", LINEAR, ["run", "C(1, E)", "C(0, E)"], "C(0, C(1, E))"),
    ("indexed first component", INDEXED, ["f", "S(Z)", "C(Z, E)", "S(Z)"], "S(Z)"),
    ("mutual outer, local inner", MUTUAL, ["f", "S(Z)", "S(Z)"], "S(Z)"),
    ("lexicographic induction", INDUCTION, [], None),
    ("match order differs from declaration",
     "fn f(b: N, a: N): N { match a { Z => b; S(j) => match b { Z => f(S(Z), j); S(k) => f(k, a); }; } }",
     ["f", "S(Z)", "S(Z)"], "S(Z)"),
    ("no outer child in this case",
     "fn f(a: N, b: N): N { match a { Z => match b { Z => Z; S(k) => f(Z, k); }; S(j) => f(j, S(b)); } }",
     ["f", "S(Z)", "S(Z)"], "Z"),
    ("a deep call elsewhere leaves a catch-all alone",
     "fn f(a: N, b: N): N { match a { S(S(c)) => f(c, Z); Z => match b { _ => Z; }; _ => b; } } law base(b: N): f(Z, b) == Z { refl }",
     [], None),
    ("deep inner child",
     "fn f(a: N, b: N): N { match a { Z => b; S(j) => match b { Z => f(j, S(Z)); S(Z) => Z; S(S(k)) => f(S(j), k); }; } }",
     ["f", "S(Z)", "S(S(Z))"], "S(Z)"),
    ("three components",
     "fn f(a: N, b: N, c: N): N { match a { Z => c; S(j) => match b { Z => f(j, S(c), c); S(k) => match c { Z => f(S(j), k, S(Z)); S(l) => f(S(j), S(k), l); }; }; } }",
     ["f", "S(Z)", "S(Z)", "S(Z)"], "S(Z)"),
]
REFUSED += [
    ("increasing", "fn f(a: N, b: N): N { match a { Z => b; S(j) => f(a, S(b)); } }", "may call itself only"),
    ("two-cycle", "fn f(a: N, b: N): N { match a { S(j) => f(j, S(b)); Z => match b { Z => Z; S(k) => f(S(Z), k); }; } }", "may call itself only"),
    ("empty by recursion", "fn f(a: N, b: N): Never { match a { Z => f(a, b); S(j) => f(j, b); } } fn bad: Never { f(Z, Z) }", "depends on itself"),
    ("same input", MUTUAL.replace("f(S(j), k)", "f(S(j), S(k))"), "may call itself only"),
    ("shadowed prefix", MUTUAL.replace("f(S(j), k)", "{ let j = S(j); f(S(j), k) }"), "may call itself only"),
    ("different inner function", MUTUAL.replace("f(S(j), k)", "g(S(j), k)"), "may call itself only"),
    ("swapped coordinates", "fn f(a: N, b: N): N { match a { Z => b; S(j) => f(b, j); } }", "may call itself only"),
    ("wrong index", INDEXED.replace("f(S(m), C", "f(m, C"), "argument of another type"),
    ("wrong induction", INDUCTION.replace("l(S(j), k)", "l(S(S(j)), k)"), "may call itself only"),
    ("wrong result", LEX.replace("== 5", "== 1"), "the two sides differ"),
    ("choose between a linear child and its result",
     "type R { E; C(R); } fn f(r: R, b: B): R { match r { E => E; C(t) => match b { T => t; F => f(t, b); }; } }",
     "does not use every value"),
    ("tail beside its result", LINEAR.replace("C(y, inner(s, Original))", "C(y, s)"), "does not use every value"),
    ("direct linear merge", LEX.replace("data List", "type List").split("  law sorted")[0] + "}", "does not use every value"),
]


# A name with its module in front.
TWO = """Spec A { data N { 0; S(N) = 1; } data C { End; More(N, C); Pair; } data Pair { Pair(N); } fn next(n: N): N { S(n) }
  fn len(c: C): N { match c { End => 0; More(x, r) => next(len(r)); _ => 0; } } data L[X] { Nil; Cons(X, L[X]); } fn id[X](x: X): X { x } }
Spec B { use A; data C { End; Stop; } data Pair { Pair(C); } fn next(n: N): N { 0 } fn id[X](x: X): X { x } }
Spec M { use A; use B; %s }"""
ACCEPTED += [(name, TWO % program, run, says) for name, program, run, says in [
    ("a function of a module", "fn f(n: N): N { A.next(n) }", ["f", "3"], "4"),
    ("the same name in the other one", "fn f(n: N): N { B.next(n) }", ["f", "3"], "0"),
    ("both in a law", " } Proof Both : M { use A; use B; law l(n: N): A.next(B.next(n)) == 1 { refl }", [], None),
    ("types and patterns", "fn f(c: A.C): N { match c { A.End => 1; A.More(x, r) => x; A.Pair => 2; } }", ["f", "More(5, End)"], "5"),
    ("a type and a constructor of one name", "fn f(p: A.Pair): B.Pair { match p { A.Pair(n) => B.Pair(B.End); } }", ["f", "A.Pair(1)"], "Pair(End)"),
    ("the module settles the type", "fn f: N { let x = B.End; match x { End => 1; Stop => 2; } }", ["f"], "1"),
    ("a constructor of a module as a function", "fn ap(g: A.C -> A.C): A.C { g(End) } fn f: A.C { ap(A.More(2)) }", ["f"], "More(2, End)"),
    ("type arguments", "fn g(l: A.L[N]): A.L[N] { A.id[A.L[N]](A.Cons(1, l)) }", ["g", "Nil"], "Cons(1, Nil)"),
    ("a module is not hidden by a parameter", "fn f(next: N): N { A.next(next) }", ["f", "1"], "2"),
    ("the own module", "fn f(n: N): N { match n { 0 => 0; S(k) => M.f(k); } }", ["f", "3"], "0"),
    ("a recursion on a pattern with its module", "fn len2(c: A.C): N { match c { A.End => 0; A.More(x, r) => A.S(M.len2(r)); _ => 0; } }", ["len2", "More(1, More(1, End))"], "2"),
    ("a recursion where one name stands alone", "fn len3(c: A.C): N { match c { A.More(x, A.More(y, r)) => S(len3(r)); More(x, r) => 1; _ => 0; } }", ["len3", "More(1, More(1, End))"], "1"),
    ("a parameter with the name of its function", "fn f(f: N): N { match f { 0 => 5; S(k) => M.f(k); } }", ["f", "3"], "5"),
    ("the own name and another", "fn next(n: N): N { 7 } fn f(n: N): N { A.next(next(n)) }", ["f", "1"], "8"),
]]
ACCEPTED += [("a constructor is not a type of the same name", "Spec A { data End { X; } } Spec B { data End { Y; } } "
    "Spec M { use A; use B; data T { End; More(T); } fn f(t: T): T { match t { End => More(End); More(x) => x; } } }", ["M.f", "End"], "More(End)")]
# The name of a type is no name of a parameter. A constructor belongs to a type and to the module that shows it.
SHOWN = "Spec S { data T; data U { K; } fn a: T; } Impl I : S { data T { K; L; } %s }"
ACCEPTED += [
    ("a type for a parameter without a name", "fn at(g: B -> B): B { g(T) } fn f(B): B { F } fn h: B { at(fn(B) { T }) }", ["h"], "T"),
    ("a parameter of its own type's name", "data D { D; H; } fn f(D): D { D } law l: f(H) == D { refl }", ["f", "H"], "D"),
    ("the constructor that a part shows", SHOWN % "fn a { I.K }", [], None),
]
REFUSED += [
    *((f"no type after a colon, {where}", program, "unknown type missing") for where, program in [
        ("in what fills a Spec", "Spec Q { data B { T; } fn f(b: B): B; } Impl I : Q { fn f(_: missing) { T } }"),
        ("in a function", "fn f(_: missing): B { T }"),
        ("in fn", "fn at(g: B -> B): B { g(T) } fn h: B { at(fn(_: missing) { T }) }"),
        ("in a law", "law l(_: missing): T == T { refl }"),
        ("in an index", "data D(_: missing) { C: D(T); }"),
        ("in a field", "data D { C(_: missing); }"),
        ("in a function type", "fn f(g: (_: missing) -> B): B { T }")]),
    ("a type as a value", "data D { C; H; } fn f(D): D { D }", "D is not a constructor of"),
    ("a parameter by the name of its type", "data D { D; H; } fn f(D): D { D } law l: f(H) == H { refl }", "the two sides differ"),
    ("another type for a parameter of fn", "fn at(g: B -> B): B { g(T) } fn h: B { at(fn(N) { T }) }", "was expected"),
    ("another type for a parameter without a name", "Spec Q { data N { Z; } data B { T; } fn f(N): N; } Impl I : Q { fn f(B) { Z } }", "but the Spec says N"),
    ("a constructor that another module shows", SHOWN % "fn a { K } fn u: U { I.K }", "I.K is not a constructor of"),
]
# A constructor that is called by a number has a module in front of it like any other.
DIGITS = """Spec A { data Bit { 0; 1; } data N { 0; S(N) = 1; } data M { 0(Bit); 250; } }
Spec B { data Bit { 0; 1; } }
Spec C { use A; use B; %s }"""
ACCEPTED += [(name, DIGITS % program, run, says) for name, program, run, says in [
    ("a number of a module", "data Two { Two(A.Bit, B.Bit); } fn f: Two { Two(A.0, B.1) }", ["f"], "Two(0, 1)"),
    ("in a pattern", "fn f(b: B.Bit): A.Bit { match b { B.0 => A.1; B.1 => 0; } }", ["f", "1"], "0"),
    ("with a field", "fn f(b: A.Bit): M { A.0(b) }", ["f", "1"], "0(1)"),
    ("with a dot it is a name, and without one a number", "fn f: M { A.250 } fn g: N { 250 } } Proof ByC : C { use A; use B; law l: g == 250 { refl }", ["f"], "250"),
]]
REFUSED += [(name, DIGITS % program, reason) for name, program, reason in [
    ("a number that is not a name", "fn f: N { A.5 }", "A does not declare 5"),
    ("a number of another module", "fn f: A.Bit { B.0 }", "B.0 is not a constructor of"),
    ("zeros in front, after a dot", "fn f: A.Bit { A.01 }", "write 1 without zeros in front"),
    ("letters after digits, after a dot", "fn f: A.Bit { A.1a }", "1a is neither a number nor a name"),
    ("a dot between numbers", "fn f: N { 1.0 }", "unexpected character '.'"),
    ("two dots", "fn f: A.Bit { A.0.1 }", "unexpected character '.'"),
    ("a number declared with a dot", "data D { C.0; }", "write a name without a dot here"),
    ("a number with a dot as where a type starts", "data D { K = A.1; }", "expected a number"),
]]
# Even a unique constructor must keep its module if dropping it would give a number.
ORIGIN = """Spec A { data D { 2; } }
Spec B { data N { 0; S(N) = 1; } }
Spec L { use A; use B; fn d: D { A.2 } } Proof ByL : L { use A; use B; %s }"""
MIXED = """Spec A {
  data N { 0; 1; }
  fn f(x:N): N { match x { 0 => 0; A.0 => 1; 1 => 1; } }
  fn g(x:N): N { match x { A.0 => 1; 0 => 0; 1 => 1; } }
}"""
ACCEPTED += [
    ("the constructor and the number", ORIGIN % "fn f: N { 2 } law value: f == S(S(0)) { refl }", ["d"], "2"),
    ("the bare pattern comes first", MIXED, ["f", "0"], "0"),
    ("the qualified pattern comes first", MIXED, ["g", "0"], "1"),
    ("a digit constructor as a function", "Spec A { data N { 0; 1(N); } fn next: N -> N { A.1 } law ok: next(1) == A.1(1); } Proof ByA : A {  law ok: next(1) == A.1(1) { refl } }", [], None),
    ("a qualified digit has an owner without a goal", "Spec A { data N { 0; } fn f: N { let x = A.0; x } }", ["f"], "0"),
]
REFUSED += [
    ("a constructor is not a number of another module", ORIGIN % "fn f: N { A.2 }", "A.2 is not a constructor of N"),
    ("a constructor is not a number of another type", "Spec A { data D { 2; } data N { 0; S(N) = 1; } fn f: N { A.2 } }", "A.2 is not a constructor of N"),
    ("a digit still needs its field", "Spec A { data N { 0; 1(N); } fn f: N { A.1 } }", "1 takes 1 fields"),
    ("zero still needs its field", "Spec A { data B { 0; 1; } data T { 0(B); } fn f: T { A.0 } }", "0 takes 1 fields"),
    ("a digit pattern still needs its field", "Spec A { data N { 0; 1(N); } fn f(x:N): N { match x { A.1 => 0; _ => 1; } } }", "1 has 1 fields"),
    ("a qualified pattern cannot match a number", ORIGIN % "fn f(x:N): N { match x { A.2 => 0; _ => 1; } }", "A.2 is not a constructor of N"),
]
# A variable gets another name only where the declaration beside it needs its own, and then one that nobody has.
PRIMES = "Spec A { data B { L; H; } fn x: B { L } fn x': B { H } %s }"
ACCEPTED += [(name, PRIMES % program, run, says) for name, program, run, says in [
    ("the new name of a variable is no declaration", "fn f(x: B): (B, B) { (A.x, A.x') }", ["f", "L"], "(L, H)"),
    ("two variables stay two", "fn f(x: B, x': B): ((B, B), (B, B)) { ((x, x'), (A.x, A.x')) }", ["f", "H", "L"], "((H, L), (L, H))"),
    ("nor another variable", "fn f(x: B, x'': B): ((B, B), (B, B)) { ((x, x''), (A.x, A.x')) }", ["f", "H", "L"], "((H, L), (L, H))"),
]]
REFUSED += [(name, TWO % program, reason) for name, program, reason in [
    ("two in sight", "fn f(n: N): N { next(n) }", "f uses next, which is declared in A and in B; write A.next or B.next"),
    ("a law about the other one", " } Proof Both : M { use A; use B; law l(n: N): B.next(A.next(n)) == 1 { refl }", "the two sides differ"),
    ("a pattern of another type", "fn f(c: A.C): N { match c { B.End => 1; _ => 0; } }", "B.End is not a constructor of"),
    ("a constructor of another type", "fn f: A.C { B.End }", "B.End is not a constructor of"),
    ("no such module", "fn f(n: N): N { Z.next(n) }", "there is no Z"),
    ("no such name", "fn f(n: N): N { A.nope(n) }", "A does not declare nope"),
    ("bound by fn with a dot", "fn ap(g: N -> N): N { g(0) } fn f: N { ap(fn(A.next) { A.next }) }", "write a name without a dot here"),
    ("declared with a dot", "fn A.f(n: N): N { n }", "write a name without a dot here"),
    ("bound with a dot", "fn f(n: N): N { let A.x = n; n }", "A.x is not a constructor"),
    ("a module that is not used", "fn f(n: N): N { n } } Spec K { use A; fn g(n: N): N { B.next(n) }", "K does not use B"),
]]
# An induction hypothesis already has an index. The written argument must
# agree with it, even for a law whose body does not produce a runtime value.
REFINE = """Spec M {
  data B { Y; N; }
  data R { E; Or(R, R); }
  data Ok(r: R) { OE: Ok(E); OL(p: R, q: R, Ok(p)): Ok(Or(p, q)); }
  fn or(a: B, b: B): B { match a { Y => Y; N => b; } }
  fn nul(r: R): B { match r { E => Y; Or(p, q) => or(nul(p), nul(q)); } }
  law bad(r: R, m: Ok(r)): nul(r) == Y;
} Proof ByM : M {  law bad(r: R, m: Ok(r)): nul(r) == Y { match m { OE => refl; OL(p, q, n) => { rewrite bad(p, n); refl }; } } }"""
VEC = "data V(n:N) { E:V(Z); C(index n:N,N,V(n)):V(S(n)); } "
NESTED = "fn f(index n:N,v:V(S(S(n)))):V(n) { match v { C(i,x,C(j,y,r)) => r; } }"
PAIR = "C(S(Z),Z,C(Z,S(Z),E))"
LE = "data Le(a:N,b:N) { LZ(index b:N):Le(Z,b); LS(index a:N,index b:N,Le(a,b)):Le(S(a),S(b)); } "
SAME = """fn cut(index a:N,index b:N,r:Le(a,b),v:V(b)):N { Z }
fn same(index n:N,index m:N,h:Le(n,S(m)),v:V(m)):N {
  match h { LZ(b) => Z; LS(a,b,r) => cut(a,b,r,v); }
}"""
# The goal says nothing about the index, so only the call can be wrong.
FIXED = """data D(n:N) { A(index m:N):D(m); K(index m:N,D(m)):D(m); }
law f(index n:N,d:D(n)):Z==Z { match d { A(m) => refl; K(m,r) => f(m,r); } }"""
ACCEPTED += [
    ("induction through evidence", REFINE, [], None),
    ("index that the goal does not mention", FIXED, [], None),
    ("refine a call", REFINE[:-1] + """
      fn left(r:R):R { match r { E => E; Or(p,q) => p; } }
      law f(r:R,m:Ok(left(r))):nul(left(r)) == Y {
        match m { OE => refl; OL(p,q,n) => { rewrite bad(p,n); refl }; }
      }
      law call(r:R,m:Ok(left(r)),w:Ok(left(r))):Ok(left(r)) {
        match m { OE => w; OL(p,q,n) => w; }
      } }""", [], None),
    ("nested evidence", REFINE[:-1] + """
      law twice(p:R,q:R,z:R,m:Ok(Or(Or(p,q),z))):nul(p)==Y {
        match m { OL(x,y,OL(a,b,w)) => bad(a,w); }
      } }""", [], None),
    ("dependent linear argument", REFINE[:-1] + """
      type Box(r:R) { Pack(index r:R):Box(r); }
      fn f(index r:R,m:Ok(r),b:Box(r)):Box(r) { match m { OE => b; OL(p,q,n) => b; } } }""",
     ["f", "Or(E,E)", "OL(E,E,OE)", "Pack(Or(E,E))"], "Pack(_)"),
    ("inner tail", VEC + NESTED, ["f", "Z", PAIR], "E"),
    ("linear inner tail", VEC.replace("data", "type") + NESTED, ["f", "Z", PAIR], "E"),
    ("another index family", "data I { L; K(I); } data W(t:I) { A:W(L); D(index t:I,W(t)):W(K(t)); } "
     "fn f(index t:I,w:W(K(K(t)))):W(t) { match w { D(i,D(j,r)) => r; } }",
     ["f","L","D(K(L),D(L,A))"], "A"),
    ("dependent sibling", VEC + "data W(n:N) { D(index i:N,V(i),V(i)):W(S(i)); } "
     "fn f(index n:N,w:W(S(S(n)))):V(S(n)) { match w { D(i,C(j,x,r),s) => s; } }",
     ["f","Z","D(S(Z),C(Z,Z,E),C(Z,S(Z),E))"], "C(_, S(Z), E)"),
    ("both indices", VEC + "fn f(index n:N,v:V(S(S(n)))):(V(S(n)),V(n)) { "
     "match v { C(i,x,C(j,y,r)) => (C(j,y,r),r); } }", ["f","Z",PAIR], "(C(_, S(Z), E), E)"),
    ("independent outer and inner indices", VEC +
     "data W(a:N,b:N) { D(index i:N,index j:N,V(i),V(j)):W(S(i),S(j)); } "
     "fn f(index a:N,index b:N,w:W(S(a),S(S(b)))):(V(a),V(b)) { match w { D(i,j,v,C(k,y,r)) => (v,r); } }",
     ["f","Z","Z","D(Z,S(Z),E,C(Z,Z,E))"], "(E, E)"),
    ("linear fields and outside resource", "type R { R(N); } "
     "type W(n:N) { A:W(Z); D(index n:N,R,W(n)):W(S(n)); } "
     "fn f(index n:N,w:W(S(S(n))),u:R):(R,R,W(n),R) { match w { D(i,x,D(j,y,r)) => (x,y,r,u); } }",
     ["f","Z","D(S(Z),R(Z),D(Z,R(S(Z)),A))","R(Z)"], None),
    ("variable computation", VEC + "fn f(index n:N,v:V(S(S(n)))):N { match v { C(i,x,r) => x; } } "
     "law g(n:N,x:N,r:V(S(n))): f(n,C(S(n),x,r)) == x { refl }", [], None),
    ("same open eliminator", VEC +
     "fn f(index n:N,v:V(S(S(n)))):N { match v { C(i,x,r) => x; } } "
     "fn g(index n:N,v:V(S(n))):N { match v { C(i,x,r) => x; } } "
     "law same(index n:N,v:V(S(S(n)))):f(n,v)==g(S(n),v) { refl } "
     "law whole(index n:N,v:V(S(S(n)))):f(n,v)==f(n,v) { match v { C(i,x,r) => refl; } }", [], None),
    ("nested priority", VEC + "fn f(index n:N,v:V(S(S(n)))):N { match v { C(i,x,C(j,y,r)) => y; _ => Z; } } "
     "law g(n:N,x:N,y:N,r:V(n)): f(n,C(S(n),x,C(n,y,r))) == y { refl }", ["f","Z",PAIR], "S(Z)"),
    ("same variable twice", "data D(a:N,b:N) { A:D(Z,Z); B1:D(Z,S(Z)); } "
     "fn f(index n:N,d:D(n,n)):N { match d { A => Z; } }", ["f","Z","A"], "Z"),
    ("repeated field", "data D(a:N,b:N) { A(index i:N):D(i,i); } "
     "law no(d:D(Z,S(Z))):Never { match d {} }", [], None),
    ("repeated argument", VEC + "data D(r:N,s:N) { D(index a:N,index b:N,V(a),V(b)):D(a,b); } "
     "fn f(index r:N,d:D(r,r)):V(r) { match d { D(a,b,u,v) => v; } }", ["f","Z","D(Z,Z,E,E)"], "E"),
    ("project a residual index", VEC + LE + SAME, ["same","S(Z)","Z","LS(Z,Z,LZ(Z))","E"], "Z"),
    ("fixed recursive index", "data D(n:N) { A(index n:N):D(n); K(index n:N,D(n)):D(n); } "
     "fn f(index n:N,d:D(n)):N { match d { A(j) => Z; K(j,r) => S(f(n,r)); } }", ["f","Z","K(Z,A(Z))"], "S(Z)"),
]
REFUSED += [
    ("wrong induction index", REFINE.replace("bad(p, n)", "bad(q, n)"), "index does not match"),
    ("keep changing index", REFINE.replace("bad(p, n)", "bad(r, n)"), "index does not match"),
    ("wrong index where nothing depends on it", FIXED.replace("f(m,r)", "f(S(m),r)"), "index does not match"),
    ("wrong refined goal", REFINE.replace("nul(r) == Y", "nul(r) == N"), "the two sides differ"),
    ("cyclic index", REFINE[:-1] + " data D(r:R,s:R) { C(index r:R,index q:R):D(r,Or(r,q)); } "
     "law f(r:R,d:D(r,r)):Y==N { match d {} } }", "no cases"),
    ("unknown sum", VEC + "fn f(index a:N,index b:N,v:V(add(a,b))):N { match v { C(i,x,r) => x; } }", "no case for E"),
    ("possible inner constructor", "data Fin(n:N) { FZ(index n:N):Fin(S(n)); FS(index n:N,Fin(n)):Fin(S(n)); } "
     "fn f(index n:N,h:Fin(S(S(n)))):N { match h { FZ(i) => Z; FS(i,FS(j,k)) => S(Z); } }", "no case for FZ"),
    ("wrong inner result", VEC + NESTED.replace("):V(n)", "):V(S(n))"), "type mismatch"),
    ("discard linear tail", VEC.replace("data", "type") + NESTED.replace("):V(n)", "):N").replace("=> r", "=> Z"),
     "does not use every value"),
    ("projection cannot change length", VEC + LE + SAME.replace("cut(a,b,r,v)", "cut(a,S(b),r,v)"), "type mismatch"),
]

IDLE = "checked\nwarning: %s: this rewrite leaves the goal as it is: "
# What fills another Spec is known only to those that use it.
KNOWN = ("Spec T { data Bit { On; Off; } fn bit: Bit; } Spec S { use T; fn p: bit == On; law q: bit == On; } "
         "Impl J : T { fn bit { On } } Impl I : S { %sfn p { refl } } Proof P : S(I) { %slaw q { refl } } ")
GET = ("Spec T { data Bit { On; Off; } fn bit: Bit; } Spec S { use T; fn get: Bit; law show: bit == On; } "
       "Impl J : T { fn bit { %s } } Impl I : S { use J; fn get { bit } } Proof P : S(I) { law show { refl } } ")
NAMED = """Spec L { data B { A; C; } type R { R1; R2; }
  fn f(x: B): R { match x { A => R1; C => R2; } }
  fn g(x: B): B { match x { A => A; C => C; } }
  law l(x: B): x == x; } Proof ByL : L {  law l(x: B): x == x { match f(%s)%s { R1 => refl; R2 => refl; } } }"""
ACCEPTED += [
    ("the Impl uses it", KNOWN % ("use J; ", ""), [], "checked"),
    # What fills one Spec is one implementation, whichever part has the `use`.
    ("only the Proof uses it", KNOWN % ("", "use J; "), [], "checked"),
    ("what the imported Impl fills", """Spec S { data B { A; C; } fn f: B; fn g: B; } Impl I : S { fn f { A } fn g { A } }
Spec R { use S; law l: g == A; } Proof P : R { use I; law l { refl } }""", [], "checked"),
    ("another Impl uses that Impl", KNOWN % ("use J; ", "") + "Spec U { use T; fn r: bit == On; } Impl K : U { use I; fn r { p } }", [], "checked"),
    ("a law says what a Spec may know", GET % "On" + "Spec Other { use S; } Proof L : Other { use S; law l: bit == On { show } }", [], "checked"),
    *((f"a law about a call that gives a resource, {name}", NAMED % case, [], "checked") for name, case in [
        ("named", ("x", " as e")), ("not named", ("x", "")), ("a call inside, named", ("g(x)", " as e")),
        ("a call inside, not named", ("g(x)", ""))]),
    *((f"what is known of a resource in its cases, {mode or 'as information'}, {goal}", """Spec L { data B { A; C; } type R { R1; R2; }
  fn f(x: B): R { match x { A => R1; C => R2; } }
} Proof ByL : L { law l(%sx: B, h: f(x) == R1): %s { match f(x) as e { R1 => refl; R2 => match h { }; } } }""" % (mode, goal), [], "checked")
      for mode in ("index ", "once ", "") for goal in ("A == A", "f(x) == R1")),
    # A `rewrite` that finds nothing leaves the proof as it is, with a warning.
    ("nothing to rewrite", "law f(a: N, b: N, e: a == a): b == b { rewrite e; refl }", [], IDLE % "7:40" + "b == b"),
    ("the Impl that is used has computed it already", """Spec None { }
Spec T { data Bit { On; Off; } fn bit: Bit; law ok: bit == On; } Impl J : T { fn bit { On } } Proof Q : T(J) { law ok { refl } }
Spec S { use T; fn g(x: Bit): Bit { match x { On => Off; Off => On; } } law test: g(bit) == Off; }
Impl K : S { use J; } Proof I : S(K) { law test { rewrite ok; refl } }""", [], IDLE % "4:51" + "Off == Off"),
    ("something to rewrite in one of the cases that share a text", "data D { D0; D1; D2; } fn k(d: D, a: N): N { match d { D1 => a; _ => Z; } } "
     "law f(a: N, d: D, e: a == Z): k(d, a) == Z { match d { D0 => refl; _ => { rewrite e; refl } } }", [], "checked"),
]
REFUSED += [
    ("a function that the Spec has already", "Spec S { data T { A; B; } fn g: T { A } fn f: T; } Impl I : S { fn g: T { B } fn f { g } }", "S.g is filled twice, by S and by I"),
    ("nobody uses it", KNOWN % ("", ""), "the two sides differ"),
    ("a Spec does not know it", KNOWN % ("use J; ", "") + "Spec Other { use T; } Proof L : Other { use T; law l: bit == On { refl } }", "the two sides differ"),
    ("nor does it know it from the Spec", GET % "On" + "Spec Other { use S; } Proof L : Other { use S; law l: get == On { refl } }", "the two sides differ"),
    ("it is filled with something else", GET % "Off", "the two sides differ"),
    ("a Proof for an Impl of another Spec", "Spec T { data B { A; } fn b: B; } Spec S { use T; fn p: b == A; } "
     "Impl J : T { fn b { A } } Proof P : S(J) { fn p { refl } }", "P is for J, which is not an Impl of S"),
    ("the removed role cannot fill a Spec", "Spec T { data B { A; } fn b: B; } Library L : T { fn b { A } }", "Library was removed"),
    ("a second Spec with the name of the first", "Spec T { data B { A; } fn b: B; } Spec L : T { fn b { A } }", "module T appears twice"),
    ("an Impl of a Proof", "Spec Base { data B { A; } } Proof T : Base { } Impl L : T { }", "L fills T, which is not a Spec"),
]


# A recursion on information that makes a resource, and limits that were numbers.
MAKE = "type R { E; C(R); } data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } "
MANY = "".join(f"data D{i} {{ C{i}(D{i+1}); }} " for i in range(250)) + "data D250 { E; } "
ACCEPTED += [
    ("a resource made from information", MAKE + "fn mk(n: N): R { match n { Z => E; S(k) => C(mk(k)); } } fn at(n: N): N { size(mk(n), Z) } "
     "fn size(r: R, n: N): N { match r { E => n; C(q) => size(q, S(n)); } }", ["at", "S(S(Z))"], "S(S(Z))"),
    ("the same with an argument that stays", MAKE + "fn mk(n: N, u: B): R { match n { Z => E; S(k) => C(mk(k, u)); } }", [], None),
    ("the same twice", MAKE + "type P { P(R, R); } fn mk(n: N): P { match n { Z => P(E, E); S(k) => match mk(k) { P(a, b) => match mk(k) { P(c, d) => "
     "P(two(a, b), two(c, d)); }; }; } } fn two(a: R, b: R): R { match a { E => b; C(q) => C(two(q, b)); } }", [], None),
    ("the same on an indexed value", MAKE + "fn mk(index n: N, v: Vec[N](n)): R { match v { VNil => E; VCons(m, x, r) => C(mk(m, r)); } }", [], None),
    ("the same at any type", "type L[A] { E; C(A, L[A]); } fn rep[A](reuse f: (reuse x: B) -> A, n: N): L[A] { match n { Z => E; S(k) => C(f(T), rep(f, k)); } }", [], None),
    ("the same for two functions", MAKE + "fn a(n: N): R { match n { Z => E; S(k) => C(b(k)); } } fn b(n: N): R { match n { Z => E; S(k) => a(k); } }", [], None),
    ("the same two steps down", MAKE + "fn mk(n: N): R { match n { S(S(k)) => C(mk(k)); _ => E; } }", [], None),
    ("the same with a law", MAKE + "fn mk(n: N): R { match n { Z => E; S(k) => C(mk(k)); } } law l(n: N): mk(S(S(n))) == C(C(mk(n))) { refl }", [], None),
    ("more than 200 types", MANY + "fn f(x: D0): D0 { x }", [], None),
]
REFUSED += [
    ("a resource made and dropped", MAKE + "fn mk(n: N): R { match n { Z => E; S(k) => { let r = mk(k); E }; } }", "does not use every value"),
    ("a resource made once and used twice", MAKE + "type P { P(R, R); } fn mk(n: N): P { match n { Z => P(E, E); S(k) => match mk(k) { P(a, b) => P(a, a); }; } }", "does not use every value"),
    ("a wrong law about it", MAKE + "fn mk(n: N): R { match n { Z => E; S(k) => C(mk(k)); } } law l(n: N): mk(S(n)) == mk(n) { refl }", "the two sides differ"),
    ("a type that grows by a list", "data G[X] { G(G[List[X]]); } fn f(x: G[N]): N { Z }", "expands without end"),
    ("a function at larger and larger types", "fn g[A](n: N, a: A): N { match n { Z => Z; S(k) => g[(A, A)](k, (a, a)); } }", "larger and larger types"),
]
REFUSED += [
    ("two parameters that change places and grow", "fn g[A, B](n: N, a: A, b: B): N { match n { Z => Z; S(k) => g[B, List[A]](k, b, Nil); } }", "larger and larger types"),
    ("functions that call each other at larger types", "fn g[A](n: N, a: A): N { match n { Z => Z; S(k) => h[List[A]](k, Cons(a, Nil)); } } fn h[B](n: N, a: B): N { match n { Z => Z; S(k) => g[B](k, a); } }", "larger and larger types"),
    ("what fills a hole has a function from the type around it", OPEN_F + "Impl I : Q { data F[A] { F(A -> N); } fn all(t) { Z } }", "may hold F itself, but not a function"),
    ("a module checked apart takes a type that refers back", """Spec Q { data N { Z; S(N); } data G; data P { C(G); L; } fn mk: P; }
Spec U { use Q; fn leaf(t: P): N { match t { L => Z; C(f) => S(Z); } } fn go: N { leaf(mk) } }
Impl I : Q { data G { G(P, P); E; } fn mk: P { C(G(L, L)) } }""", "refers back to P"),
]


# The equations of the indices, solved to the end.
EQ = "data Eq2(a: N, b: N) { Rf(index a: N): Eq2(a, a); } data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); } " \
    "data Fin(n: N) { FZ(index n: N): Fin(S(n)); FS(index n: N, Fin(n)): Fin(S(n)); } type Ve(n: N) { VE: Ve(Z); VC(index n: N, Ve(n)): Ve(S(n)); } "
ROWS = """Spec M { data K { Left; Right; } data Nm { Many; } data D { Flat; Deeper(D); } data Sy { Eat(K); Read(Nm); } data Ss { None; Then(Sy, Ss); }
data V(x: Nm) { Many_(D): V(Many); }
data Vs(ss: Ss) { Empty: Vs(None); Word(w: K, q: Ss, D, Vs(q)): Vs(Then(Eat(w), q)); Part(x: Nm, q: Ss, V(x), Vs(q)): Vs(Then(Read(x), q)); }
fn after(vs: Vs(Then(Eat(Right), Then(Read(Many), None)))): D { match vs { Word(w, q, t, r) => match r { Part(x, u, b, z) => match b { Many_(d) => %s; }; }; } } }"""
ACCEPTED += [
    ("a tree for a list of symbols", ROWS % "Deeper(d)", [], None),
    ("two variables outside", EQ + "law f(a: N, b: N, e: Eq2(S(a), S(b))): a == b { match e { Rf(c) => refl; } }", [], None),
    ("a hypothesis moves along", EQ + "fn f(index a: N, index b: N, e: Eq2(S(a), S(b)), v: Vec[N](a)): Vec[N](b) { match e { Rf(c) => v; } }", [], None),
    ("a resource moves along", EQ + "fn f(index a: N, index b: N, e: Eq2(S(a), S(b)), v: Ve(a)): Ve(b) { match e { Rf(c) => v; } }", [], None),
    ("a field that runs", EQ + "data W(n: N) { A(k: N, Fin(k)): W(S(k)); } fn g(i: Fin(Z)): N { Z } fn f(w: W(S(Z))): N { match w { A(k, i) => g(i); } }", [], None),
    ("a call that goes on later", EQ + "data P5(b: N, a: N) { Mk(index k: N): P5(k, add(k, S(Z))); } law f(a: N, e: P5(Z, S(a))): a == Z { match e { Mk(k) => refl; } }", [], None),
    ("a younger value", EQ + "law f(b: N, v: Vec[N](b), m: N, e: Eq2(S(b), S(S(m)))): Vec[N](S(m)) { match e { Rf(c) => v; } }", [], None),
    ("values that run stay", EQ + "data Eq3(a: N, b: N) { Rg(a: N): Eq3(a, a); } fn f(a: N, b: N, e: Eq3(S(a), S(b))): (N, N) { match e { Rg(c) => (a, b); } } "
     "fn go(a: N): (N, N) { f(a, a, Rg(S(a))) }", ["go", "S(Z)"], "(S(Z), S(Z))"),
]
REFUSED += [
    ("a tree of another type", ROWS % "d2", "unknown name d2"),
    ("an equation about another variable", EQ + "law f(a: N, b: N, c: N, e: Eq2(S(a), S(b))): a == c { match e { Rf(d) => refl; } }", "the two sides differ"),
    ("an equation in a circle", EQ + "law f(a: N, e: Eq2(a, S(a))): a == Z { match e { Rf(d) => refl; } }", "the two sides differ"),
    ("a circle does not leave the case out", EQ + "law f(a: N, e: Eq2(a, S(a))): Never { match e { } }", "no cases"),
    ("a function is not turned round", EQ + "data P4(a: N) { Mk(index k: N, Fin(k)): P4(add(k, k)); } fn f(index a: N, e: P4(add(a, a))): Fin(a) { match e { Mk(k, i) => i; } }", "type mismatch"),
    ("an index does not run through an equation", EQ + "fn f(index a: N, b: N, e: Eq2(S(b), S(a))): N { match e { Rf(c) => a; } }", "does not use every value"),
    ("a resource that moved is used twice", EQ + "type W2(n: N) { W2(index n: N, Ve(n), Ve(n)): W2(n); } "
     "fn f(index a: N, index b: N, e: Eq2(S(a), S(b)), v: Ve(a)): W2(b) { match e { Rf(c) => W2(b, v, v); } }", "does not use every value"),
    ("a resource that moved is dropped", EQ + "fn f(index a: N, index b: N, e: Eq2(S(a), S(b)), v: Ve(a)): N { match e { Rf(c) => Z; } }", "does not use every value"),
]


# Each side has 2**41 - 1 nodes when unfolded. The two computations are
# different even though they give the same normal form.
def nested(name, x, n):
    return (name + "(") * n + x + ")" * n


TREE = """Spec Sharing {
  data Tree { Leaf; Fork(Tree, Tree); }
  fn d(x: Tree): Tree { Fork(x, x) }
  fn id(x: Tree): Tree { x }
  fn e(x: Tree): Tree { Fork(id(x), x) }
  law go(x: Tree): %s == %s;
} Proof BySharing : Sharing { law go(x) { refl } }"""
ACCEPTED.append(("shared normal forms", TREE % (nested("d", "x", 40), nested("e", "x", 40)), [], "checked"))
REFUSED.append(("different leaves", TREE % (nested("d", "x", 6), nested("e", "Leaf", 6)), "the two sides differ"))
REFUSED.append(("both edges consume the resource",
                "type R { R(N); } type W { Pair(R, R); } fn twice(x: R): W { Pair(x, x) }",
                "does not use every value"))


# What nobody uses is checked too, at types nobody knows.
ACCEPTED.append(("an unused type with parameters", "Spec U { data N { Z; } data P[A, B] { O; W(A, P[A, B]); L(A -> B, N); } type Q[A] { E; C(A, Q[A]); } }", [], None))
for name, body, reason in (
        ("an unknown type in it", "data F[X] { K(Nope); }", "unknown type Nope"),
        ("a constructor twice in it", "data F[X] { K(X); K(X); }", "repeats a constructor name"),
        ("itself in front of an arrow in it", "data F[X] { K(F[X] -> X); }", "but not a function or a pair with F inside"),
        ("ever larger arguments in it", "data F[X] { K(F[(X, X)]); }", "expands without end")):
    REFUSED.append((name, "Spec U { data N { Z; } %s }" % body, reason))

# Nothing is read and then left out.
BESIDE = "Spec U { data N { Z; O; } fn at(g: N -> N): N { g(Z) } type R { R; } data T { K(N, N); } %s }"
ACCEPTED.append(("how one name is used", BESIDE % "fn f(r: R): R { let once s = r; s } fn g(x: N): N { let index _ = x; Z } fn h: N { at(fn(reuse x) { x }) }", [], "checked"))
for name, body, reason in (
        ("the use of an index", "data D(index n: N) { D: D(Z); }", "an index of D stands only in types"),
        ("the use of a parameter without a type", "fn f: N { at(fn(once x) { x }) }", "parameter x is used differently from its type"),
        ("the use of a pair", "fn f(p: (N, N)): N { let once (x, y) = p; x }", "'let' says how one name is used"),
        ("the use of a constructor", "fn f(t: T): N { let reuse K(x, y) = t; x }", "'let' says how one name is used"),
        ("an equation without a name", "fn f(x: N): N { match x as _ { Z => Z; O => O; } }", "'as _' names nothing"),
        ("a hole named by a keyword", "fn f: N { ?fn }", "expected a name before 'fn'"),
        ("a hole named by a number", "fn f: N { ?0 }", "expected a name before '0'"),
        ("a hole named by a type", "fn f: N { ?N }", "a hole is named like a variable"),
        ("another number behind @", "fn f(x: N): N { x@3 }", "only @2 can follow a name")):
    REFUSED.append((name, BESIDE % body, reason))
ACCEPTED.append(("a word that was a keyword", BESIDE % "fn f(for: N): N { for }", [], "checked"))

# Modules rely on each other in one direction.
ACCEPTED.append(("a module used on two ways", "Spec A { data N { Z; } } Spec B { use A; } Spec C { use A; use B; }", [], "checked"))
for name, program, reason in (
        ("a module that uses itself", "Spec A { use A; }", "A uses itself"),
        ("a module used twice", "Spec B { data N { Z; } } Spec A { use B; use B; }", "A uses B twice"),
        ("two modules that use each other", "Spec A { use B; } Spec B { use A; }", "A and B use each other"),
        ("three modules in a circle", "Spec A { use B; } Spec B { use C; } Spec C { use A; }", "A and C use each other"),
        ("a Spec that uses what fills it", "Spec S { use I; data N; } Impl I : S { data N { Z; } }", "S refers to I, which was not given")):
    REFUSED.append((name, program, reason))


def call(program, run=()):
    text = program if program.startswith("Spec") else "Spec M {\n%s\n%s\n}" % (BASE + (" } Proof ByM : M {" if "law " in program else ""), program)
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / "Case.yuta"
        path.write_text(text)
        p = subprocess.run([BIN, *(["run", path, "--", *run] if run else [path])], capture_output=True, text=True, timeout=60)
    return p.returncode, (p.stdout + p.stderr).replace(f"{path}:", "").strip()


# 未知の型のまま等式、状態、箱、依存する型をそれぞれ検査する。
OPEN = {
    "the same with an unknown type": "Q.V, Q.len",
    "hidden": "Q.State, Q.st",
    "open only": "Q.Box, Q.wrap, Q.open_, Q.ow",
    "unknown types, each over the ones before it": "Q.State, Q.H, Q.K, Q.next, Q.step",
}
assert OPEN.keys() <= {name for name, _, run, _ in ACCEPTED if not run}


def accepted(case):
    name, program, run, says = case
    code, out = call(program, run)
    if not run:
        result = "checked, open: " + OPEN[name] if name in OPEN else "checked"
        assert out.splitlines()[0] == result, (name, out)
    assert code == 0 and says in (None, out), (name, out)


def refused(case):
    name, program, reason, *run = case
    code, out = call(program, run)
    assert code == 1 and reason in out, (name, out)


with concurrent.futures.ThreadPoolExecutor(4) as pool:
    list(pool.map(accepted, ACCEPTED))
    list(pool.map(refused, REFUSED))
print("limits of the single language: passed")
