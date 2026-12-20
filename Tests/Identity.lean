import Tests.ClientTree

/-! K4.5d: test proposed reuse conditions, without changing the checker. -/
namespace Yuta.K2.Tests.Identity
open Conv Conv.Strategy Mixed Resources

-- Same syntax, context modes, inferred result type and layout.
-- Only the contract INSIDE the function type changes.
def before := Strategy.inputs .linear
def after := Strategy.inputs .erased
def useFn := Strategy.call
example : modes before = modes after := rfl
example : Conv.infer 8 before useFn = Conv.infer 8 after useFn := rfl
example : layout before = layout after := rfl
#guard (Conv.check 8 before useFn).isSome
#guard (Conv.infer 8 after useFn).isSome
#guard (Conv.check 8 after useFn).isNone
#guard (recheck 8 after useFn (mark 8 before useFn)).isSome
#guard (rebuild .name 8 after useFn (mark 8 before useFn)).isSome
#guard (generate .name 8 after useFn).isNone

-- Same tree, same code, different type: these stage outputs cannot
-- be used to infer type validity against the old expected type.
def ret (k : Calls) := Ctx.bind .nil .linear (funTy k)
def v : Term 1 := .var 0
example : mark 8 (ret .once) v = mark 8 (ret .many) v := rfl
example : generate .name 8 (ret .once) v = generate .name 8 (ret .many) v := rfl
#guard (Conv.verify 8 (ret .once) v (wk onceTy)).isSome
#guard (Conv.verify 8 (ret .many) v (wk onceTy)).isNone

-- A family of 64 ordered transitions. Fix the client's syntax, its
-- result and its outer modes. Vary only the provider's argument mode.
def allModes : List Mode := [.linear,.erased,.reuse,.ghostReuse]
def ctx (a b : Mode) := Ctx.bind
  (.bind .nil .linear (.pi .once b (funTy .many) (wk onceTy))) a (wk (funTy .many))
def changes := allModes.flatMap fun a => allModes.flatMap fun b =>
  allModes.map fun c => (a,b,c)
def report (a b c : Mode) :=
  let old := ctx a b
  let new := ctx a c
  let stale := mark 8 old useFn
  let cached := recheck 8 new useFn stale
  let clean := Conv.check 8 new useFn
  ((Conv.check 8 old useFn).isSome, cached.isSome, clean.isSome,
    (cached.isSome != clean.isSome), (decide (rebuild .name 8 new useFn stale ≠ generate .name 8 new useFn)),
    (decide (rebuild .value 8 new useFn stale ≠ generate .value 8 new useFn)))
def rows := changes.map fun (a,b,c) => report a b c
#guard changes.all fun (a,b,c) =>
  (Conv.infer 8 (ctx a b) useFn).isSome &&
  Conv.infer 8 (ctx a b) useFn == Conv.infer 8 (ctx a c) useFn &&
  Conv.formed 8 (ctx a b)
def countIf (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) :=
  (rows.filter fun (a,b,c,d,e,g) => f a b c d e g).length
def totals := [rows.length, countIf (fun a _ _ _ _ _ => a),
  countIf (fun a b c _ _ _ => a && b && !c),
  countIf (fun a _ _ d _ _ => a && d),
  countIf (fun a _ _ _ e _ => a && e),
  countIf (fun a _ _ _ _ f => a && f)]
#guard totals == [64,32,10,10,18,18]
#guard countIf (fun a b c _ e f => a && b && c && e && f) == 8
-- Split the mismatches into successful-but-different code vs false success.
def differentCode (s : Policy) (a b c : Mode) : Bool :=
  let old := ctx a b
  let new := ctx a c
  (Conv.check 8 old useFn).isSome &&
    match rebuild s 8 new useFn (mark 8 old useFn), generate s 8 new useFn with
    | some x, some y => x != y
    | _, _ => false
#guard (changes.filter fun (a,b,c) => differentCode .name a b c).length == 8
#guard (changes.filter fun (a,b,c) => differentCode .value a b c).length == 8
end Yuta.K2.Tests.Identity
