import Foundations.F12

namespace Yuta.F12.Runtime
open Research K76 K70.Rights K10 K10.Retry K10.Storage

-- Same operational inputs as K10.3. The client can be compiled before
-- the storage registry and boot data are supplied.
def linked (b : Certificate) (store : Storage.Verified) : F10.Linked :=
  ⟨b.verified,b.target.key.world,store.device,store.law⟩

def placed (b : Certificate) (store : Storage.Verified) (xs : Records) :
    F10.Placed (linked b store) :=
  ⟨⟨b.target.key.world,b.target.key,xs⟩,rfl,b.target.request⟩

def seed (b : Certificate) (store : Storage.Verified) (xs : Records) :
    F10.Boot (placed b store xs) :=
  ⟨store.device.load xs,store.law.initial xs,start b.target.key,rfl,initial _⟩

def runImage (b : Certificate) (image : Image b.verified) (store : Storage.Verified)
    (xs : Records) (h : Host) (boot : F10.Boot (placed b store xs)) : Except String Observation :=
  match exec store.device b.target.request (policy b.target h) image.code boot.ledger boot.state with
  | none => .error "execution failed"
  | some (tr,(z,l),s) =>
    let rs := tr.filterMap id
    let r := report b.target h rs z.1 l
    if r.trace.map (·.reply.committed) = rs then .ok ⟨r,store.device.read s⟩
    else .error "response mismatch"

theorem sameAsK103 (b : Certificate) (img : Image b.verified) (store : Storage.Verified)
    (xs : Records) (h : Host) :
    runImage b img store xs h (seed b store xs) = Storage.observe store.device b h xs := by
  have eq : exec store.device b.target.request (policy b.target h) img.code
      (start b.target.key) (store.device.load xs) = storeRun store.device b h xs :=
    bootCorrect (p := linked b store) (d := placed b store xs) img (seed b store xs) _
  unfold runImage Storage.observe
  simp only [seed,eq]
  cases storeRun store.device b h xs <;> rfl

-- CLI simulates a serialized host: a successful acquisition returns no
-- second grant. This is deliberately not a source of external authority.
def startOnce (b : Certificate) (img : Image b.verified) (store : Storage.Verified)
    (xs : Records) (h : Host) (pool : F10.Pool (placed b store xs)) :=
  match F10.acquire pool with
  | none => Except.error "missing host grant"
  | some (boot,rest) => (runImage b img store xs h boot).map fun o => (o,rest)

def demo (src first second x y : String) (issue : Bool) : Except String String := do
  let dest := if first == second then fixed else switched
  let b ← certify src dest
  let img := compile b.verified
  let h := scripted (← reply x) (← reply y)
  match select first second dest.request with
  | .error msg => throw msg
  | .ok registry =>
    let store := deploy registry b
    let pool := if issue then some (seed b store prior) else none
    let (o,rest) ← startOnce b img store prior h pool
    unless rest.isNone do throw "grant still available"
    return s!"{printReport o.receipt}\nsaved={display o.saved}"

end Yuta.F12.Runtime
