# Yuta

[日本語](README.ja.md) · [Try it](#try-it) · [Examples](Examples/README.md) · [Theory](docs/theory.md) · [Apache 2.0](LICENSE)

**Let's build a world without software bugs.**

Yuta is a programming language in which you can prove that a program is correct and that it meets non-functional requirements such as limits on work, memory safety, and memory use.

## Properties of Yuta

Yuta has the following properties. Together they let you state what a program must satisfy, prove that it does, and have the proof checked by machine.

**Dependent types.** Types can depend on values, so you write a specification as a type and its proof as a program, in the same language. "The output equals the input" and "this takes 2n steps" are both types. When the proof type-checks, it has been verified, and the property holds for every input the specification allows.

**Linear types.** A value declared as a resource must be used exactly once. Using it twice or dropping it is a compile-time error. If an API hands out a memory block or a session as a linear value, forgetting to release it and releasing it twice are both rejected before the program runs.

**Referential transparency.** Replacing an expression with its value does not change the result. You can reason about a program by rewriting equals for equals, and use the same step in a proof. This is proved in Lean 4 for the kernel, and for source programs [under stated conditions](Yuta/Surface/Transparency/README.md).

**Separate `Spec`, `Impl`, and `Proof`.** Client code is checked against the `Spec` alone, without seeing the implementation. You can replace an implementation and prove the new one against the same `Spec`, and the client's proofs still hold. To know what is guaranteed, a reviewer reads the `Spec`.

**A small kernel.** The rules that decide what is accepted take [about 1,000 lines of Lean](Yuta/Kernel/README.md). The checker is proved in Lean to accept exactly what those rules accept, and every accepted term is proved to terminate. Proofs may come from a person, a search, or an AI: they all pass the same check, so you do not have to trust their author.

## What you can prove

In Yuta you can specify and prove not only that an answer is correct, but also cost, memory isolation, authorization, and compatibility. These requirements are usually covered by tests, reviews, and monitoring. Yuta accepts each of these examples today:

| Requirement | What is proved |
|---|---|
| [Amount of work](Examples/CopyCost/Spec.yuta) | Copying n bits takes exactly 2n reads and writes. |
| [Memory use](Examples/CopyCost/Spec.yuta) | Copying n bits fills exactly n output cells. |
| [No leaks](Examples/Allocator/Client.yuta) | When all nested allocation scopes end, the memory map, including free space, is back in its initial state. |
| [Memory isolation](Examples/Allocator/Laws.yuta) | Writing to one live block does not change what is read from another. |
| [Authorization](Examples/SignedCommand.yuta) | Only authorized commands are accepted, assuming that verified signatures are authentic and the signer signs only authorized commands. |
| [Backward compatibility](Examples/Compatibility.yuta) | The new reader recovers every message written by the old encoder. |
| [Data migration](Examples/Queue/Move.yuta) | Moving a queue to another implementation preserves item order, and adding the same item to both keeps them in agreement. |

**These are statements about a model written in the `Spec`.** Work and memory are counted in the units the `Spec` defines, not in seconds or in the memory of the whole process. The allocator is a model of a memory map, not of a machine's RAM.

## Example: put the cost in the specification

You write the specification, the implementation, and the proof separately. Take the amount of work and memory use from the table above, for a function that copies a list of bits.

First, the `Spec` states the correct result, the number of reads and writes, and the number of output cells as laws:

```text
Spec CopyCost {
  // ... data types, and the functions output, steps, cells, length, twice

  fn copy(xs: Bits): Run;    // Run is a sequence of Read and Write

  law correct(xs: Bits): output(copy(xs)) == xs;
  law work(xs: Bits): steps(copy(xs)) == twice(length(xs));
  law space(xs: Bits): cells(copy(xs)) == length(xs);
}
```

Next come the implementation, in an `Impl`, and the proof by induction on the list, in a `Proof`:

```text
Impl OnePass : CopyCost {
  fn copy(xs) {
    match xs { Nil => Done; Cons(b, r) => Read(Write(b, copy(r))); }
  }
}

Proof ByInduction : CopyCost(OnePass) {
  law correct(xs) { match xs { Nil => refl; Cons(b, r) => rewrite correct(r); refl; } }
  law work(xs) { match xs { Nil => refl; Cons(b, r) => rewrite work(r); refl; } }
  law space(xs) { match xs { Nil => refl; Cons(b, r) => rewrite space(r); refl; } }
}
```

Yuta rejects an implementation that breaks the specification. If it reads each bit twice, for example, the copy is still correct, but the law about work fails, and Yuta gives a counterexample:

```text
the law work is false at xs = Cons(Off, Nil)
```

Full source: [Spec](Examples/CopyCost/Spec.yuta) · [Impl](Examples/CopyCost/OnePass.yuta) · [Proof](Examples/CopyCost/Proof.yuta)

## What is proved and what is not

The kernel's rules and the checker are proved correct. The translation from source to the kernel and the generation of executables still have unproved parts.

| Part | Status |
|---|---|
| Accepted terms have the stated type, and their evaluation terminates | Proved in Lean |
| The checker decides exactly the kernel's rules | Proved in Lean |
| When no hole is left, an empty type has no accepted term (consistency) | Proved in Lean |
| `yuta run` agrees with the kernel's computation | Proved in Lean, for a large enough step limit |
| Execution on an abstract heap machine never reads freed memory, never frees twice, and leaves nothing unreachable from the result | Proved in Lean. It [covers the abstract machine](docs/design/memory-safety.md), not the machine behind `yuta run` or WebAssembly's real memory |
| Translation from `.yuta` source to the kernel | **Not proved in general.** Each program is read a second time by a separate procedure and compared with what the kernel checked |
| `yuta build`, which writes a WebAssembly executable | **Experimental.** The proof that it preserves results is not finished, so it relies on tests |

So trusting a proof like the one above means trusting, besides the kernel, Lean 4 itself, Yuta's parser and name resolution, the comparison above, and that the `Spec` says what you mean. If the output says `checked, open: ...`, the result also assumes that the listed items can be filled in. [Theory](docs/theory.md) lists every theorem, its assumptions, and the open gaps.

## Compared with other languages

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

Counting work or memory in a model, as in the example, is not unique to Yuta. Dafny, Lean, and Verus can state such properties too.

## Goal

The goal is to write systems software in Yuta, up to an operating-system kernel, with its proofs. That is not possible yet. Next on the way are proofs that:

- a generated executable, not only the abstract machine, never reads or writes freed memory
- no permitted schedule leads to deadlock
- after a power failure during a write, the last committed state can be restored

## Try it

Once Yuta is built, you can check the example above as it stands. Install [elan](https://github.com/leanprover/elan), then run these commands. The build takes a few minutes.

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

## Learn more

- [Examples](Examples/README.md)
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
