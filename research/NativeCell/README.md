# A native lifetime witness

Run `sh research/NativeCell/check.sh` at the repository root. The script builds
in a temporary directory with the pinned Lean, clang, libleanshared and the
bundled mimalloc thread-heap visitor. Tested on arm64 macOS.

`Probe.lean` uses the existing ownership model's Cell as a native object.
Lean generates the constructor, alias creation and consuming reads. The C
harness owns both references after unpacking the pair, frees its shell,
and passes each reference once to the generated reader. It observes the
single-thread header count while the cell is live. After the last read it
compares integer addresses against live allocator blocks, including the
nested Option object. Reclamation means return to the allocator, not return
of pages to the OS.

`Research.Ownership.NativeCell.sound` proves that
accepted closed recordings at one address project to the specified sequence
of allocations and disposals with a fixed disjoint frame. Changes in positive
reference counts preserve one ticket. The script checks the measured example
with Lean's kernel. The address is a numeric label, not a dereferenceable
Lean pointer. Reuse with a new generation is tested on synthetic recordings.

The trusted observation boundary includes the harness, runtime, allocator
visitor, native compiler and completeness of the event recording. Snapshots
do not establish what happened between observations. This is a focused
experiment, not a proof of C semantics, compiler correctness, or a one-to-one
layout for the evaluator's array slots. It does not cover concurrent or
persistent objects, allocation failure, large Nat payloads or cyclic graphs.

## IssuedRun execution

Run `sh research/NativeCell/check-issued.sh` at the repository root. It
uses the pinned Lean sources and compiles a private copy. The production
target does not import this directory.

### From a measured address list to ownership

`HoldsAll` records ownership of a set of addresses. The interval in
`OwnRange` and the list in `dispose` use the same rule for removing a
ticket. For native slots, `Lifetime.stored` also identifies the payload
at each address. Since the issuance trace starts empty with no outside
frame, `Lifetime.resident` recovers the current generation from
`traceValid` and `Join.remaining`. A payload alone would not establish
local ownership with a nonempty frame.

1. `AutoRegion.Joint.Closure.Native.boundary`
   uses the index of each distinct address in insertion order. One
   induction in `interval` covers growth and reverse suffix removal.
2. `History` needs only distinct addresses and a prefix length within
   bounds. `grow` and `trim` follow from `interval`. The suffix after
   trimming (`History.retired`) and the prefix after final disposal
   (`Lifetime.release`) both reach empty cells at generation one.
   In each case `traceValid` and `Join.absent` imply loss of the ticket.
   The final disposal trace is a witness and does not prescribe the
   order used by the runtime destructor.
3. `handoff` needs only distinct addresses and an in-range slot. It uses `transfer` and `writeValid`. A producer can own
   the shell before a retag, then pass the same generation to the array.
   A new logical slot therefore need not cause a native allocation.
4. `observed` checks the measured length against the direct worker's
   pre-shrink size. `bridge_iff` obtains closure from `IssuedRun.physical`.
   For a closed heap, correspondence requires exactly one distinct address
   per returned slot. `Corresponds.tickets` uses `lifetime_iff` for native
   addresses and `allocateRange` for logical indices, including aliased
   children. `cells` and `tickets` are proof-only.

### Measurements and limits

Each test runs twice. The first exposes the worker result before shrinking.
Lean checks by definitional equality that the resulting pair is the one
specified by `IssuedRun.execute`. The probe builds the shrink loop from
the installed Lean source and checks each actual pop with mimalloc. The
second calls `IssuedRun.execute` with the linked runtime's bulk shrink.
The observer checks the same sizes and surviving ordered child indices
on both paths. It records box addresses at `Driver.save` in DirectWork,
checks constructor creation or exclusive retag in JointClosure, and checks
that each address is absent after release. It never dereferences retired
addresses. The tests include returning 15 slots from 31 and returning
one or two slots from three.

The C observer requires nonempty, exclusive thread-local results, small
indices and the root at the last retained slot. Index edges are distinct
from native strong references. The array owns its boxes. Reusing a field
index does not duplicate that box's ticket. Absent fields are omitted.

The observer, compiler and allocator remain trusted. The proofs do not
identify every allocator event between samples, cover all auxiliary
objects, or prove that the compiler implements the modeled transitions.
A retag says nothing about when the original shell was allocated.
