# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Yuta is a dependently typed programming language with linear types.** Write a specification, implementation, and proof in Yuta to check that your code satisfies its specification.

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
