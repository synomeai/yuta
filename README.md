# Yuta

[日本語](README.ja.md) · [Try it](#try-it) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language in which you can prove that a program is correct and that it meets non-functional requirements such as limits on work, memory safety, and memory use.

## Properties of Yuta

Yuta has the following properties.

**Dependent types.** Specifications, programs, and proofs share one language. A proof that type-checks covers every input the specification allows, not only the ones you tested. Cost can be part of the specification: a copy function that reads each bit twice is [rejected with a counterexample](Examples/CopyCost/README.md), even though its result is correct.

**Linear types.** A resource must be used exactly once, so using it twice or dropping it is a compile-time error. If an API hands out memory blocks or sessions as linear values, the type checker catches a forgotten release as well as a double free.

**Referential transparency.** You can derive properties of a program by equational reasoning, and prove in the same way that a refactoring keeps its meaning. That substitution preserves results is proved in Lean 4 for the kernel, and for source programs [under stated conditions](Yuta/Surface/Transparency/README.md).

**Separate `Spec`, `Impl`, and `Proof`.** Clients depend only on the `Spec`. Swap in a faster implementation, prove that it meets the same `Spec`, and the clients' proofs stand as they are. In review, the `Spec` tells you what is guaranteed.

**A small kernel.** You can accept a proof written by an AI or found by a search without trusting its author. Every proof goes through the same check, and the rules of acceptance fit in [about 1,000 lines of Lean](Yuta/Kernel/README.md). The checker is proved in Lean to decide exactly those rules.

## What you can prove

Requirements that are usually left to tests, reviews, and monitoring can be specified and proved. Yuta accepts each of these examples today:

| Requirement | What is proved |
|---|---|
| [Amount of work](Examples/CopyCost/README.md) | Copying n bits takes exactly 2n reads and writes. |
| [Memory use](Examples/CopyCost/README.md) | Copying n bits fills exactly n output cells. |
| [No leaks](Examples/Allocator/Client.yuta) | When all nested allocation scopes end, the memory map, including free space, is back in its initial state. |
| [Memory isolation](Examples/Allocator/Laws.yuta) | Writing to one live block does not change what is read from another. |
| [Authorization](Examples/SignedCommand.yuta) | Only authorized commands are accepted, assuming that verified signatures are authentic and the signer signs only authorized commands. |
| [Backward compatibility](Examples/Compatibility.yuta) | The new reader recovers every message written by the old encoder. |
| [Data migration](Examples/Queue/Move.yuta) | Moving a queue to another implementation preserves item order, and adding the same item to both keeps them in agreement. |

Work and memory are proved for a model defined in the `Spec`, not for seconds or the memory of the whole process. `yuta build`, which generates executables, is experimental, and its translation is not proved correct. See [what is proved and what is not](docs/scope.md).

## How Yuta differs from other languages

| Language | Where Yuta is stronger |
|---|---|
| [Dafny](https://dafny.org/) | **Whether a proof is accepted does not depend on an SMT solver.** Dafny's verifier uses [Boogie and Z3](https://dafny.org/dafny/DafnyRef/DafnyRef), and Z3 can time out on some expressions. In Yuta the proof itself is kept as a term, and the kernel's rules alone decide whether it is accepted. |
| [Verus](https://verus-lang.github.io/verus/guide/overview.html) | **A checker proved correct in Lean, not Z3, decides whether a proof is accepted.** [Verifying the verifier itself is not a goal of Verus](https://verus-lang.github.io/verus/guide/overview.html). Verus also attaches specifications to functions and [traits](https://verus-lang.github.io/verus/guide/traits.html), whereas Yuta keeps them in a `Spec` of their own, so you can swap the implementation and its proof as separate modules. |
| [Lean 4](https://lean-lang.org/) | **Types enforce how a resource is used.** Lean manages resources at run time by [reference counting](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/). Yuta's type checker rejects a resource that is forgotten or used twice. The division into `Spec`, `Impl`, and `Proof` is also part of the language's syntax. |
| [Rust](https://www.rust-lang.org/) | **You can prove that a function computes what you intend.** In Rust this is [left to tests](https://doc.rust-lang.org/book/ch11-00-testing.html). Rust also [does not guarantee the absence of memory leaks](https://doc.rust-lang.org/book/ch15-06-reference-cycles.html), whereas dropping a linear value in Yuta is a compile-time error. |

Yuta is still at the research stage, and it does not yet match any of these languages in track record, libraries, or development tools.

## Try it

Install [elan](https://github.com/leanprover/elan), then run these commands. The build takes a few minutes.

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
```

```sh
# Check the implementation and the proof
.lake/build/bin/yuta Examples/CopyCost/Spec.yuta Examples/CopyCost/OnePass.yuta Examples/CopyCost/Proof.yuta
# checked

# Run a function
.lake/build/bin/yuta run Examples/CopyCost/Spec.yuta Examples/CopyCost/OnePass.yuta Examples/CopyCost/Proof.yuta -- copy 'Cons(On, Cons(Off, Nil))'
# Read(Write(On, Read(Write(Off, Done))))

# Search for an implementation and a proof, given only the Spec
.lake/build/bin/yuta fill Examples/CopyCost/Spec.yuta
```

`yuta fill` finds both for this example. The search is heuristic and often finds nothing for larger specifications.

## Goal

The goal is to write systems software in Yuta, up to an operating-system kernel, with its proofs. That is not possible yet. Next on the way are proofs that:

- a generated executable never reads or writes freed memory
- no permitted schedule leads to deadlock
- after a power failure during a write, the last committed state can be restored

## Learn more

- [Examples](Examples/README.md)
- [What is proved and what is not](docs/scope.md)
- [Language guide](docs/language.md)
- [Kernel and its proofs](Yuta/Kernel/README.md)
- [Building an executable](docs/surface/build.md) (experimental)
- [All documents](docs/index.md)

Most documents are in Japanese.

To check the proofs and run the language tests:

```sh
lake build Yuta               # kernel and language implementation proofs
sh Tests/Transparency/run.sh  # referential transparency: proofs, axioms, examples
lake build yuta Tests source-meaning one-link one-parser round-trip host qualified arithmetic-forms compiled yuta-wasm
python3 Tests/run.py          # language tests
```
