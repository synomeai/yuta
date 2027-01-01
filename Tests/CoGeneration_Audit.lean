import Yuta.Kernel_CoGeneration_Allocation
import Yuta.Kernel_CoGeneration_Extension

namespace CoGeneration
open Kernel
def bit : Expr := .push true .empty
def shared : Expr := .bind bit (.cat (.var 0) (.var 0))
def copied : Expr := .cat bit bit
#guard infer [] shared == some (2,1)
#guard infer [] copied == some (2,2)
#guard run [] shared 1 == some ([true,true],0)
#guard run [] copied 1 == none
#guard run [] copied 2 == some ([true,true],0)
#guard infer [] (.var 0) == none
#guard infer [] (.bind bit .empty) == some (0,1)
#guard run [] (.bind bit .empty) 0 == none
#guard infer [] (.bind bit (.bind .empty (.var 1))) == some (1,1)
#print axioms initial
#print axioms exact
#print axioms rebuild
#print axioms computedIff
#print axioms Extension.represents
#print axioms Extension.funded
#print axioms Kernel.checking
#print axioms Kernel.unique
#print axioms Kernel.fundamental
#print axioms Kernel.predict
#print axioms minimum
#print axioms Kernel.accepts
#print axioms Kernel.twoSplits
end CoGeneration
