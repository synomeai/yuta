# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta lets you prove what your program does and reason about the resources it uses.

- **Dependent types** express specifications in types.
- **Linear types** let the checker enforce how many times a resource is used.
- **Formal verification** lets you write programs and proofs in the same language.

Yuta separates specifications, implementations, and proofs. As software evolves, you can keep a specification fixed and check each new implementation against it.

## What can you prove?

| Engineering question | Property checked in Yuta |
|---|---|
| How much work and storage does a copy require? | [CopyCost](Examples/CopyCost.yuta) proves that copying *n* bits preserves the input sequence, takes 2*n* read/write steps, and uses *n* output cells. |
| Can a write corrupt another allocation? | [Allocator](Examples/Allocator/Laws.yuta) proves that writing to one live block preserves the value read from a distinct live block. |
| Can a new reader handle old messages? | [Compatibility](Examples/Compatibility.yuta) proves that the new reader recovers every payload written by the old encoder. |
| Can a queue change representation without losing its contents? | [Queue](Examples/Queue/Move.yuta) proves that migration preserves the sequence of items and that subsequent insertions keep the two representations in sync. |

The copy example counts operations and output cells in an explicit model. It does not predict elapsed time or peak process memory.

## Example

Upgrade a header from V1 to V2 and keep the rest of the file intact. Here is the rule from [Format](Examples/Format/Spec.yuta).

```text
law success(x: Byte, tail: List[Byte]):
  upgrade(Cons(V1, Cons(x, tail))) == Ok(Cons(V2, Cons(x, tail)));
```

`Cons` puts one item at the front of a list. The same `x` and `tail` appear on both sides, so the rule covers every nonempty payload in this model.

- **Spec** declares the operations and laws.
- **Impl** defines how the operations work. [Direct](Examples/Format/Direct.yuta) returns the original input on failure. [Rebuild](Examples/Format/Rebuild.yuta) reconstructs it.
- **Proof** shows why each law holds for that implementation. Look below the implementation in either file.

## Try it

Install [elan](https://github.com/leanprover/elan) and run these commands from the repository root. The first build downloads the [pinned Lean toolchain](lean-toolchain) if needed.

```sh
lake build -q
yuta=.lake/build/bin/yuta
d=Examples/Format

"$yuta" "$d/Spec.yuta" "$d/Direct.yuta"
# checked

"$yuta" Examples/CopyCost.yuta
"$yuta" Examples/Compatibility.yuta
"$yuta" Examples/Allocator/Spec.yuta Examples/Allocator/FirstFit.yuta Examples/Allocator/Laws.yuta

"$yuta" run "$d/Spec.yuta" "$d/Direct.yuta" -- upgrade 'Cons(V1, Cons(Data, Nil))'
# Ok(Cons(V2, Cons(Data, Nil)))

"$yuta" run "$d/Spec.yuta" "$d/Rebuild.yuta" -- upgrade 'Cons(V1, Nil)'
# Err(Truncated, Cons(V1, Nil))
```

### Break a promise

In a copy of `Direct.yuta`, replace the successful return value `Ok(Cons(V2, Cons(x, tail)))` with `Ok(Cons(V1, Cons(x, tail)))`. Check the edited file against the original specification. Yuta reports a concrete input that exposes the bug.

```text
the law success is false at x = V1, tail = Nil
```

The converter left the V1 header in place. The proof failed even though the return type was still correct.

## What does a proof cover?

A proof covers the laws you wrote. This example models a file as a list of symbols. It says nothing about disk writes or power failures. Two implementations can also differ in any behavior the specification leaves open.

Yuta is a research preview. The core uses quantitative type theory. See the [Lean 4 proofs](Yuta/Kernel/README.md) and [theory guide](docs/theory.md) for the scope of strong normalization, type preservation, and consistency.

## Explore further

Most detailed guides are in Japanese.

- [Language guide](docs/language.md) and [examples](Examples/README.md) for writing a component.
- [Queue](Examples/Queue) for moving state between implementations. The [Japanese walkthrough](README.ja.md) includes the command.
- [Theory and proof status](docs/theory.md) for assumptions and limitations.
- [Research notes](research/README.md) for experiments and earlier designs.

To check the Lean development and run the language tests, use Python 3 and the pinned toolchain.

```sh
lake build Yuta
lake build Tests source-meaning one-link host
python3 Tests/run.py
```

Licensed under the [Apache License 2.0](LICENSE).
