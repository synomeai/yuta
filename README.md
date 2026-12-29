# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language for proving that code meets its specification, including limits on work and memory use.

- **Dependent types** let you express specifications as types and write programs and proofs in the same language.
- **Linear types** let you require exactly one use of a resource, such as a memory block, at compile time.
- **Referential transparency** means replacing an expression with its value preserves program behavior. Lean 4 proofs cover substitution in the kernel and, [under stated conditions](#referential-transparency), in source programs. [Further proofs](research/MeaningSharedEvaluation.lean) establish conditions for sharing a computed value.

## Properties proved in Yuta

| Area | Guarantee under the linked specification and model |
|---|---|
| [Leak prevention](Examples/Allocator/Client.yuta) | When all nested allocation scopes end, the entire memory map returns to its initial state, including free space. |
| [Memory isolation](Examples/Allocator/Laws.yuta) | Writing to one live block preserves the value read from another. |
| [Memory use](Examples/CopyCost.yuta) | Copying n bits uses exactly n output cells. |
| [Work](Examples/CopyCost.yuta) | Copying n bits takes exactly 2n reads and writes in total. |
| [Correctness](Examples/CopyCost.yuta) | For every input bit string, the copy matches the input. |
| [Backward compatibility](Examples/Compatibility.yuta) | The new reader recovers every message written by the old encoder. |
| [Data migration](Examples/Queue/Move.yuta) | Migrating a queue preserves item order. Adding the same item to both versions preserves agreement. |
| [Command authorization](Examples/SignedCommand.yuta) | If verified signatures are authentic and the signer signs only authorized commands, the receiver accepts only authorized commands. |

The copy model counts output cells, reads, and writes. It excludes peak process memory and elapsed time.

## Future applications

These are proposed verification goals.

| Area | Property to prove |
|---|---|
| Memory safety | A stale reference cannot read or write freed memory. |
| Concurrency | No permitted schedule leads to deadlock. |
| Crash recovery | After a power failure during a write, the system can restore the last committed state. |
| Refactoring | The original and revised implementations produce identical outputs for every input the specification permits. |
| AI-generated code | A generated implementation meets predefined correctness and memory requirements. |

## Specifications, implementations, and proofs

You can keep a specification (`Spec`) fixed and write a proof (`Proof`) for each implementation (`Impl`). In the [file format example](Examples/Format), two implementations upgrade a V1 header to V2 while preserving the payload.

## Referential transparency

If `id` is the identity function, replacing the right-hand side of `let x = id(A); f(x)` with `A` does not change the result. Yuta justifies such replacements by reduction in its kernel.

**If two terms reduce to a common term, then substituting each of them into the same body also gives results that reduce to a common term.** This also holds when the variable occurs in the result type. It follows from [`joinOpen`](Yuta/Kernel/OneContext/Conversion.lean) in the kernel.

For source programs, two theorems are proved in Lean, under conditions on reading in a closed world and on name binding.

- `acceptedSubstitution`: when two expressions of the same type are bound by `let`, their agreement under kernel reduction carries over to the body and its result type.
- `acceptedInline`: when a `let` binding can be removed without changing what its variables refer to, the expressions before and after have the same kernel term and type.

These theorems do not guarantee that type inference and usage checking succeed again after an arbitrary rewrite. See the [assumptions and scope](Yuta/Surface/Transparency/README.md) and the [Lean theorems](Yuta/Surface/Transparency/Substitution/Accepted.lean).

`yuta run` checks its inputs and then evaluates the call once. It uses the execution machine when every declaration has a body, and normalizes in the kernel when a declaration is still undefined. The checked return type and the computed result give the printed answer. Error diagnosis does not run the call again.

A separate [evaluator](Tests/SourceProof/Meaning.lean) that runs source programs directly and compares them with the kernel is used only in tests.

## Build and verify

Yuta is a research preview. Install [elan](https://github.com/leanprover/elan), then run the following commands.

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
.lake/build/bin/yuta Examples/CopyCost.yuta
# checked
```

To compile a checked program, see [Build an executable with `yuta build`](docs/surface/build.md) (experimental WebAssembly).

To check the proofs and run the language tests:

```sh
lake build Yuta               # kernel and language implementation proofs
sh Tests/Transparency/run.sh  # referential transparency: proofs, axioms, examples
lake build yuta Tests source-meaning one-link one-parser round-trip host qualified arithmetic-forms compiled yuta-wasm
python3 Tests/run.py          # language tests
```

[Examples](Examples/README.md) · [Language guide](docs/language.md) · [Kernel proofs](Yuta/Kernel/README.md) · [Documentation](docs/index.md) (mostly in Japanese)
