# Yuta

[日本語](README.ja.md) · [Try it](#try-it) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language in which you can prove that a program is correct and that it meets non-functional requirements such as limits on work, memory safety, and memory use.

## Properties of Yuta

Yuta has the following properties.

**Dependent types.** Instead of choosing test cases, you check every input the specification allows. You write correctness and cost as types, and the type checker verifies the proof.

**Linear types.** The type checker finds a forgotten release or a double free of memory or a session, before you have to look for it in review or in production. A value declared as a resource must be used exactly once, or the program does not compile.

**Referential transparency.** You can read and rewrite code by replacing expressions, without tracking hidden state. That substitution preserves results is proved in Lean 4 for the kernel, and for source programs [under stated conditions](Yuta/Surface/Transparency/README.md).

**Separate `Spec`, `Impl`, and `Proof`.** You can replace an implementation without rewriting the code and proofs that use it. Clients depend only on the `Spec`, and in review the `Spec` tells you what is guaranteed.

**A small kernel.** You can accept a proof written by an AI or an outside contributor without trusting its author. Every proof goes through the same check. The rules of acceptance are [about 1,000 lines of Lean](Yuta/Kernel/README.md), and the checker is proved to decide exactly those rules.

## What you can prove

Here are situations that often cause trouble in development and operations. Yuta accepts each of these examples today.

| Situation | What you can prove in Yuta | What you gain |
|---|---|---|
| A change makes the code do more work | [Copying n bits takes exactly 2n reads and writes, and exactly n output cells](Examples/CopyCost/README.md) | An extra read or write is rejected at check time with a counterexample, even if the result is correct |
| Memory is leaked or corrupted | [The memory map is back in its initial state when all allocation scopes end](Examples/Allocator/Client.yuta). [Writing to one live block does not affect another](Examples/Allocator/Laws.yuta) | Instead of hunting for hard-to-reproduce bugs under load, you show that no sequence of operations causes them |
| A permission check is missing | [Only authorized commands are accepted](Examples/SignedCommand.yuta), assuming that verified signatures are authentic and the signer signs only authorized commands | The assumptions are written in the specification, so an audit knows where to look |
| A new version cannot read old data | [The new reader recovers every message the old version wrote](Examples/Compatibility.yuta) | Before release, you cover everything the old version could have written, not only the samples you have |
| A migration changes the data | [Moving a queue to another implementation keeps its order and the result of adding to it afterwards](Examples/Queue/Move.yuta) | You know before migrating that the new side gives the same results |
| An implementation is rewritten | [Two implementations meet the same file-format specification](Examples/Format/Spec.yuta) | You check against the `Spec` that clients are not affected |
| Code comes from an AI or a generator | [An implementation and a proof found by `yuta fill`](#try-it) pass the same check as those written by hand | You can focus your review on the `Spec` instead of following generated code line by line |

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
