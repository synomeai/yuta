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

Yuta is at the research stage. If you need a track record, these languages are a better fit. They are also ahead of Yuta in libraries, editor support, and proof automation.

| Language | How code is checked | Where it is ahead of Yuta |
|---|---|---|
| [Dafny](https://dafny.org/) | A program verifier [built on Boogie and the Z3 SMT solver](https://dafny.org/dafny/DafnyRef/DafnyRef) | The solver discharges many proof steps. It compiles to C#, Java, JavaScript, Go, and Python, and has IDE plugins and industrial users. |
| [Lean 4](https://lean-lang.org/) | Dependent types, with proofs checked by a [small trusted kernel](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/) | Mathlib has over a million lines of formalized mathematics. `grind` and `bv_decide` automate proofs. AWS uses it to verify Cedar, its authorization language. |
| [Verus](https://verus-lang.github.io/verus/guide/overview.html) | Specifications and proofs written in Rust syntax, checked with Z3 | It verifies low-level Rust code, including concurrent code. [Published work](https://verus-lang.github.io/verus/publications-and-projects/) includes verified OS kernels. |
| [Rust](https://www.rust-lang.org/) | Ownership and borrow checking. Whether a function does what you intend is [left to tests](https://doc.rust-lang.org/book/ch11-00-testing.html) | It is a general-purpose systems language with a large ecosystem, and is [used in the Linux kernel](https://docs.kernel.org/rust/index.html). |

That said, Yuta differs in these ways:

- **Compared with Dafny and Verus,** Yuta does not ask an SMT solver whether a proof holds. A proof is a term, and a checker proved correct in Lean checks it. The price is that you write more of the proof yourself.
- **Compared with Lean,** Yuta builds in resources that must be used exactly once, and the division into `Spec`, `Impl`, and `Proof`.
- **Compared with Rust,** Yuta can prove what a function computes. A linear value also cannot be silently dropped, whereas Rust [does not guarantee the absence of leaks](https://doc.rust-lang.org/book/ch15-06-reference-cycles.html).

Proving work or memory use for a model is not unique to Yuta. Dafny, Lean, and Verus can state such properties too.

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
