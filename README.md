# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language for proving what your code does, how much work it performs, and how it manages memory.

## Keeping up with faster software development

As AI speeds up development, we need to check that each change still meets the same requirements. Yuta lets you keep a specification fixed and verify new implementations against it, whoever wrote them.

## What can you prove?

### Examples checked in Yuta

| Area | Proven property |
|---|---|
| [Leak prevention](Examples/Allocator/Client.yuta) | After all nested allocation scopes end, the entire memory map returns to its initial state, including free space. |
| [Memory isolation](Examples/Allocator/Laws.yuta) | Writing to one live block preserves the value read from another. |
| [Work](Examples/CopyCost.yuta) | Copying n bits takes exactly 2n read and write operations in total. |
| [Storage](Examples/CopyCost.yuta) | Copying n bits uses exactly n output cells. |
| [Backward compatibility](Examples/Compatibility.yuta) | The new reader recovers every payload written by the old encoder. |
| [Data migration](Examples/Queue/Move.yuta) | Migration preserves queue order. Inserting the same item into both versions preserves agreement. |
| [Command authorization](Examples/SignedCommand.yuta) | If verified signatures are authentic and the signer signs only authorized commands, the receiver accepts only authorized commands. |

Each proof covers the linked specification and model. The copy example counts output cells and makes no claim about peak process memory. The signature example does not establish cryptographic security or replay protection.

### Future applications

| Area | Property to prove |
|---|---|
| Crash recovery | After a power failure during a write, restarting restores the last committed state. |
| Privacy | Changing only secret inputs leaves public outputs unchanged. |
| Concurrency | No permitted schedule leads to a cycle of tasks waiting forever for each other's locks. |
| Numerical computing | For every input in the specified range, even intermediate integer operations stay within bounds. |
| AI-generated changes | A rewritten function returns the same result as the original for every input allowed by the specification. |

## How it works

Dependent types let you express specifications as types and write programs and proofs in the same language. Linear types let you require exactly one use of a resource. Yuta separates specifications (`Spec`), implementations (`Impl`), and proofs (`Proof`).

### Referential transparency (in progress)

Replacing an expression with its value should preserve the meaning of the program. [Lean 4 proofs](research/SharedEvaluation.lean) establish that successful evaluations of the same entry in the same environment yield a unique value that can be shared in a pure consumer. The general substitution theorem for arbitrary Yuta source contexts is still in progress.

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
"$yuta" Examples/Allocator/Spec.yuta Examples/Allocator/FirstFit.yuta Examples/Allocator/Laws.yuta Examples/Allocator/Client.yuta
"$yuta" Examples/SignedCommand.yuta
# checked, open: the signature interface remains abstract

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
