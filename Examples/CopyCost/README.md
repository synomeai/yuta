# Put the cost in the specification

[日本語](README.ja.md)

This example proves the amount of work and the memory use of a function that copies a list of bits, as well as its correctness. The specification, the implementation, and the proof are written separately.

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

Full source: [Spec](Spec.yuta) · [Impl](OnePass.yuta) · [Proof](Proof.yuta)

Work and memory are counted in the units the `Spec` defines. `Read` and `Write` each cost one step, and each `Write` fills one output cell. Stack frames and runtime bookkeeping are not counted.
