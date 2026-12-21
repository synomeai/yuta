import K11.H.Dialog

namespace Yuta.K11.H.Dialog.Tests

def src := include_str "../Examples/Environment/Dialog.yuta"
def load (s : String) (budget := 2) : Session :=
  match build s with
  | .error _ => .ret .invalid
  | .ok o => drive budget (start o)

def sample := load src
#guard checkRoute sample
#guard !checkRoute (load (src.replace "pick(yes,no,x)" "pick(no,yes,x)"))
#guard !checkRoute (load src 1)

def device (first last : Bool) : Handler Nat Bool Nat Nat :=
  fun s c => ([c],some (if s == 0 then first else last,s+1))

#guard run (device true true) sample 0 == ([1,2],some (.ok 1,2))
#guard run (device true false) sample 0 == ([1,2],some (.ok 0,2))
#guard run (device false true) sample 0 == ([1,3],some (.ok 1,2))
#guard run (device false false) sample 0 == ([1,3],some (.ok 0,2))

def failing (onCall : Nat) : Handler Nat Bool Nat Nat :=
  fun s c => if s == onCall then ([99],none) else device true false s c

#guard run (failing 0) sample 0 == ([99],none)
#guard run (failing 1) sample 0 == ([1,99],none)
#guard run (device true true) (load src 1) 0 == ([1],some (.limit,1))
#guard run (device true true) (drive 2 none) 0 == ([],some (.vmError,0))

-- A failed request with no valid VM continuation must abort.
def broken := drive 2 (some (.pair (some (.atom 1)) (some (.atom 4))))
#guard run (failing 0) broken 0 == ([99],none)
#guard run (device true true) broken 0 == ([1],some (.vmError,1))

def block (c : Nat) : Prog (Option Nat) Bool Bool :=
  .ask none fun _ => .ask (some c) .ret

def machine (w : Handler Nat Bool Nat Nat) : Handler (Option Nat) Bool Nat (Nat × Bool) :=
  fun (s,ready) i => match i with
  | none => ([],some (false,s,true))
  | some c =>
    if ready then
      let o := w s c
      (o.1,o.2.map fun (b,t) => (b,t,false))
    else ([98],none)

def Inv (s : Nat) (u : Nat × Bool) := u = (s,false)

theorem valid (w : Handler Nat Bool Nat Nat) : Valid w (machine w) Inv block := by
  rintro s u c h
  unfold Inv at h
  subst u
  simp [run,block,cont,machine]
  cases e : w s c with
  | mk l m =>
    rcases m with _|⟨b,t⟩
    · exact .failed _
    · simp; exact .done _ ⟨rfl,rfl⟩

example (w : Handler Nat Bool Nat Nat) (s : Nat) :
    Related (Result Inv) (run w sample s)
      (run (machine w) (lower block sample) (s,false)) :=
  preserve (valid w) _ rfl

#guard run (machine (device false true)) (lower block sample) (0,false) ==
  ([1,3],some (.ok 1,2,false))
#guard run (machine (failing 1)) (lower block sample) (0,false) == ([1,99],none)

-- Only the concrete source-to-certificate computation uses native evaluation.
theorem checkedSource : checkRoute sample = true := by native_decide
theorem builtRoute : sample = route := routeSound sample checkedSource

theorem actual {S E : Type} (w : Handler Nat Bool E S) (s : S) :
    run w sample s = run w route s := by rw [builtRoute]

end Yuta.K11.H.Dialog.Tests
