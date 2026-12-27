# Yuta

[日本語](README.ja.md) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language for proving that code meets its specification, including limits on work and memory use.

- **Dependent types** let you express specifications as types and write programs and proofs in the same language.
- **Linear types** let you require exactly one use of a resource, such as a memory block, at compile time.
- **Separate specifications, implementations, and proofs** let you keep one `Spec` and provide a `Proof` for each `Impl`. See [two implementations of the same specification](Examples/Format).

## Copying n bits

[CopyCost.yuta](Examples/CopyCost.yuta) proves that the copy matches the input, takes exactly **2n reads and writes in total**, and uses **n output cells**. The model counts one read and one write per bit and excludes runtime overhead.

```text
law work(xs: Bits): steps(copy(xs)) == twice(length(xs)) {
  match xs { Nil => refl; Cons(b, r) => { rewrite work(r); refl }; }
}
```

Add an extra read per bit and the output still matches, but the proof of `work` fails.

## Try it

Install [elan](https://github.com/leanprover/elan), then run the following commands.

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
.lake/build/bin/yuta Examples/CopyCost.yuta
# checked
```

## More verified examples

| Example | What the proof guarantees |
|---|---|
| [Allocator](Examples/Allocator/Client.yuta) | When all nested allocations end, the memory map returns to its initial state. |
| [Memory isolation](Examples/Allocator/Laws.yuta) | Writing to one live block leaves the contents of another unchanged. |
| [Backward compatibility](Examples/Compatibility.yuta) | The new reader recovers every payload written by the old encoder. |
| [Queue migration](Examples/Queue/Move.yuta) | Moving a queue to another implementation preserves item order. |
| [Command authorization](Examples/SignedCommand.yuta) | If verified signatures are authentic and the signer signs only authorized commands, the receiver accepts only authorized commands. |

## Proof status

Yuta is a research preview. The [Lean 4 proofs](research/SharedEvaluation.lean) cover sharing a computed value in a pure consumer. General referential transparency is still under study.

[Language guide](docs/language.md) · [Kernel proofs](Yuta/Kernel/README.md) · [Documentation](docs/index.md) (mostly in Japanese)
