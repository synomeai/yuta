import K10.StorageDemo
namespace Yuta.K10.Storage.Tests
open Retry

def retry := include_str "../Examples/Retry/Retry.yuta"
def once := include_str "../Examples/Retry/Once.yuta"
def req := fixed.request

-- Raw devices are used only in the negative experiments.
def raw (d : Device) (s : String) (a z : Reply) := do
  let b ← certify s fixed
  observe d b (scripted a z) prior

def saved (d : Device) (s : String) (a z : Reply) :=
  ((raw d s a z).map Observation.saved).toOption

#guard saved damaged once .refused .accepted == some prior.reverse
#guard saved Forward.device once .refused .accepted == some prior
#guard saved damaged retry .refused .refused == some prior
#guard saved damaged retry .refused .accepted == some (prior.reverse ++ [req])
#guard saved damaged retry .accepted .refused == some (prior ++ [req])
#guard ((raw damaged once .refused .accepted).map Observation.receipt).toOption ==
  ((raw Forward.device once .refused .accepted).map Observation.receipt).toOption
#guard saved (switching Forward.device Reverse.device rawCopy) retry .refused .accepted ==
  some (prior.reverse ++ [req])

-- A clean sample, or a correct but uncertified implementation, cannot grant admission.
#guard stableAt damaged [] req && stableAt damaged [req] req
#guard !stableAt damaged prior req
#guard (admit ⟨damaged,none⟩ [] req).toOption.isNone
#guard (admit ⟨Forward.device,none⟩ prior req).toOption.isNone
#guard (link retry "broken" "reverse").toOption.isNone
#guard (link retry "forward" "broken").toOption.isNone
#guard (link retry "forward" "unknown").toOption.isNone
#guard (link (retry.replace "submit(next)" "submit(ticket)") "forward" "reverse").toOption.isNone

def runExample (a b : String) (x y : Reply) (xs : Records) :=
  (do
    let image ← link retry a b
    let result ← image.run (scripted x y) xs
    return result.saved : Except String Records).toOption

#guard runExample "forward" "forward" .accepted .refused prior == some (prior ++ [req])
#guard runExample "reverse" "reverse" .refused .accepted prior == some (prior ++ [req])
#guard runExample "forward" "reverse" .refused .accepted prior == some (prior ++ [req])
#guard runExample "reverse" "forward" .refused .refused prior == some prior
#guard runExample "reverse" "forward" .lost .accepted [] == some [req]
#guard runExample "forward" "reverse" .refused .lost [req,req] == some [req,req,req]

example (b : Certificate) (host : Host) (xs : Records) :
    observe Forward.device b host xs = observe Reverse.device b host xs :=
  interchangeable forward reverse b host xs

end Yuta.K10.Storage.Tests
