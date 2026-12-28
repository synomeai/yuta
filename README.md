# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language for proving that code meets its specification, including limits on work and memory use.

- **Dependent types** let you express specifications as types and write programs and proofs in the same language.
- **Linear types** let you require exactly one use of a resource, such as a memory block, at compile time.
- **Referential transparency (in progress)** means replacing an expression with its value preserves program behavior. [Lean 4 proofs](research/SharedEvaluation.lean) establish conditions for sharing a computed value. The general proof for Yuta is still in progress.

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

[Examples](Examples/README.md) · [Language guide](docs/language.md) · [Kernel proofs](Yuta/Kernel/README.md) · [Documentation](docs/index.md) (mostly in Japanese)
