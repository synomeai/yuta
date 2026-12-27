# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Yuta is a dependently typed programming language with linear types and machine-checked proofs about its core language.** You write a specification, implement it, and prove that the implementation satisfies the specification. Yuta checks all three.

| Feature | What it lets you express |
|---|---|
| Dependent types | A result type can depend on an input value. For example, the type of a vector can include its length. |
| Linear types | A function can require that an argument be used exactly once. The checker tracks logical uses and runtime uses separately. |
| Specifications and proofs | Two implementations of the same API can discharge the same proof obligations independently. |

The core uses **quantitative type theory** to track variable use. The [metatheory](#what-does-a-proof-cover) is formalized in Lean 4. Yuta is a research preview.

## What happens when you replace a file converter?

Suppose a converter upgrades a file from V1 to V2. It must keep the contents intact. If it cannot upgrade the file, it must return the original input and explain why.

| Input | Expected result |
|---|---|
| V1 followed by data | Change the header to V2 and keep the data |
| V1 alone | Report a truncated file and return the original input |
| Empty input | Report a missing header |
| Any other header | Report an unknown format and return the original input |

Here is the success rule from [the specification](Examples/Format/Spec.yuta).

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

The following theorems describe the core language. Each link leads to the proof and its assumptions.

| Property | Guarantee |
|---|---|
| [Strong normalization](Yuta/Kernel/Parameters/Strong.lean) | Every reduction sequence of a well-typed term in a well-formed context over a declared signature terminates. |
| [Type and usage preservation](Yuta/Kernel/OneContext/Module.lean) | Reducing an accepted term preserves its type and respects its resource budget. |
| [Consistency](Yuta/Kernel/OneContext/Module.lean) | In a complete, well-formed module, no accepted term inhabits a data type with no constructors. |
| [Execution agreement](Yuta/Kernel/OneContext/Runs.lean) | For accepted entries in a complete module, the execution machine and the kernel agree on observable results. |

These guarantees concern the formalized core and machine. They do not establish memory safety of native code or a general theorem for replacing arbitrary expressions in every source context.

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
