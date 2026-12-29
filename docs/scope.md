# What is proved and what is not

[日本語](scope.ja.md)

The kernel's rules and the checker are proved correct. The translation from source to the kernel and the generation of executables still have unproved parts.

| Part | Status |
|---|---|
| Accepted terms have the stated type, and their evaluation terminates | Proved in Lean |
| The checker decides exactly the kernel's rules | Proved in Lean |
| When no hole is left, an empty type has no accepted term (consistency) | Proved in Lean |
| `yuta run` agrees with the kernel's computation | Proved in Lean, for a large enough step limit |
| Execution on an abstract heap machine never reads freed memory, never frees twice, and leaves nothing unreachable from the result | Proved in Lean. It [covers the abstract machine](design/memory-safety.md), not the machine behind `yuta run` or WebAssembly's real memory |
| Translation from `.yuta` source to the kernel | **Not proved in general.** Each program is read a second time by a separate procedure and compared with what the kernel checked |
| `yuta build`, which writes a WebAssembly executable | **Experimental.** The proof that it preserves results is not finished, so it relies on tests |

So trusting a proof written in Yuta means trusting, besides the kernel, Lean 4 itself, Yuta's parser and name resolution, the comparison above, and that the `Spec` says what you mean. If the output says `checked, open: ...`, the result also assumes that the listed items can be filled in. [Theory](theory.md) (in Japanese) lists the theorems, their assumptions, and the open gaps.

Laws about work and memory hold for the model written in the `Spec`. They are not proofs about seconds, the memory of the whole process, or a machine's RAM.
