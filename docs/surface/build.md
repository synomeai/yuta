# Build an executable (experimental)

`yuta build FILE.yuta ... -- OUT [-- FUNCTION]` checks the files once and
writes a new executable. The translation is experimental: the proof that it
keeps the answers is not finished. Copy just that file. It contains
WebAssembly, the layout of its values and the JavaScript that calls it. Build it with `yuta` alone.
To run it, you need `/bin/sh` and Node.js 22 or later (`node` on PATH).
For Cloudflare Workers, see [below](#build-a-cloudflare-worker).

## Count lines, words and bytes

Run these commands from the repository root. Choose a fresh name if
`./wc` already exists.

~~~sh
lake build -q yuta
.lake/build/bin/yuta build Examples/Tool/Talk.yuta Examples/Tool/Steps.yuta \
  Examples/Count/Count.yuta Examples/Tool/Decimal.yuta Examples/Tool/Wc.yuta -- wc
printf 'one two\n' | ./wc
# 1 2 8
~~~

Without a function, the files must fill [Tool](../../Examples/Outside/Tool.yuta).
The command supplies the declarations used by the [loop](outside.md).
The executable reads standard input and writes standard output. It takes
`[--from FILE] [--to FILE] [--chunk N] [--] [ARGUMENT]`. For example, replace
the last three source files above with `Examples/Tool/Grep.yuta`, write
`-- grep` and run `./grep two`. No matching line gives exit status 1.

## Call a function

~~~sh
.lake/build/bin/yuta build Examples/Word/Word.yuta -- flip -- Word.flipByte
./flip 5
# 250
~~~

Names resolve as in `yuta run`. Give one value per argument, or `-` for one
call per nonempty line with tabs between inputs. Use constructors such as
`'Cons(V1, Nil)'`, pairs or decimal numbers that fit their type and one
unsigned 64-bit word. If a number on the way exceeds 64 bits, the executable
stops without an answer, while `yuta run` goes on. Use `yuta run` for
expressions or to check each answer against the kernel.

A build reports unfinished proofs and holes even outside the chosen function.
It also refuses open Specs and interfaces it cannot read or print, such as
functions that take or return another function. It leaves an existing OUT alone. A successful build
prints one experimental notice on standard error. A missing `node` or
`linear memory exhausted` stops the executable with status 3.

## Build a Cloudflare Worker

`--worker` writes `OUT.wasm` and an ES module `OUT.mjs` instead. Workers
[compile no bytes at run time](https://developers.cloudflare.com/workers/runtime-apis/web-standards/),
so the module imports the other file. Keep both in one directory and give the
`.mjs` to Wrangler as `main`. No compatibility flag is needed.

~~~sh
.lake/build/bin/yuta build --worker Examples/Tool/Talk.yuta Examples/Tool/Steps.yuta \
  Examples/Tool/Grep.yuta -- grep
# grep.mjs and grep.wasm
curl --data-binary @README.md 'https://YOUR-WORKER/?arg=Yuta'
~~~

| Built from | Request | Response |
|---|---|---|
| a tool | the body is its input, `?arg=` its argument | what it wrote, with its exit status in `yuta-exit` |
| `-- FUNCTION` | one call per nonempty line, tabs between inputs | one answer per line; 400 if an input does not fit |

A run without an answer gives 500 and the reason. For another protocol, import
the module from your own Worker: `call("5")` takes and returns text, and
`await run(arg, stream)` gives `{code, written}`.

Each request has its own WebAssembly memory. The input of a tool is streamed, but its
output is held until it stops, because its status is known only then. An isolate has
[128 MB](https://developers.cloudflare.com/workers/platform/limits/) for all of
its requests. A state of cells is large: `grep` keeps an unfinished line in 24
bytes per byte, so one line of 3 MB already needs about 72 MB.

## What is checked

| Claim | Evidence |
|---|---|
| A closed program passed checking and rereading, with the comparisons in `Reread.Preserves`. | Proved in [Closed.preserves](../../Yuta/Surface/Closed.lean). |
| On a successful `run` call the machine's visible value agrees with the kernel's answer. | Checked on each call, with [Kernel.observe_iff](../../Yuta/Surface/Observation.lean) proved in Lean. |
| The [compiler](compiler.md) and its optimizations preserve those answers. | Proof in progress. Compiled calls are compared in [compiled.py](../../Tests/compiled.py). |
| The emitted bytes, memory management and JavaScript implement the intended calls and I/O. | Tests only, including [tools.py](../../Tests/tools.py), [rows.py](../../Tests/rows.py) and, for Workers, [worker.py](../../Tests/worker.py). |
