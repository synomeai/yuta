import research.K70Records
import research.K70Sharing
import research.K70Rights
import research.K70Borrow

namespace Research.K70.Tests
open Yuta.K7 Borrow
#guard (check 16 scope good).isSome
#guard (compile 16 scope good).isSome
#guard (infer scope alias).isSome
#guard (check 16 scope alias).isNone
#guard (infer scope writeDuring).isNone
#guard (check 16 scope (deferRead .once)).isSome
#guard (infer scope (deferRead .many)).isSome
#guard (check 16 scope (deferRead .many)).isNone
#guard (infer scope returnedAndKept).isSome
#guard (check 16 scope returnedAndKept).isNone
#guard (check 16 (pools false) (cross false true)).isSome
#guard (check 16 (pools true) (cross true false)).isSome
#guard (check 16 (pools true) (cross true true)).isNone
#guard (check 16 readAPI protectedRead).isSome
#guard (check 16 readAPI duplicateRead).isNone
#guard (check 16 naked unsafeReads).isSome
#guard (compile 16 issuer minted).isSome
#guard (check 16 receipts (returnBoth true)).isNone
example : compile 16 receipts (returnBoth false) =
    some (.split (.var 0) (.pack none none)) := rfl
example : compile 16 readAPI protectedRead = some (.app (.var 0) (.var 1)) := rfl
#guard (check 16 (fragments true) adjacentPair).isSome
#guard (check 16 (fragments false) adjacentPair).isNone
end Research.K70.Tests
