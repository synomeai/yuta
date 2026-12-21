import K10.StorageDemo

namespace Yuta.K10.Storage.Completion
open Retry

inductive Store | forward | reverse deriving DecidableEq

def Store.name : Store → String
  | .forward => "forward"
  | .reverse => "reverse"

def Store.value : Store → Storage.Verified
  | .forward => Storage.forward
  | .reverse => Storage.reverse

def store (name : String) (x : Request) : Except String Store := do
  match name with
  | "forward" => return .forward
  | "reverse" => return .reverse
  | _ =>
    match catalog name with
    | .error e => throw e
    | .ok candidate =>
      match admit candidate prior x with
      | .error e => throw e
      | .ok _ => throw "unregistered storage implementation"

-- An independently registered conversion for the concrete pair.
def stack (xs : Records) : Reverse.Stack :=
  ⟨xs.foldl (fun acc x => x :: acc) []⟩

theorem stackRead (xs acc : Records) :
    (xs.foldl (fun a x => x :: a) acc).reverse = acc.reverse ++ xs := by
  simp

def direct : Transfer Forward.device Reverse.device :=
  ⟨stack, fun xs => by simpa [Reverse.device,Forward.device,stack] using stackRead xs []⟩

inductive Rule | copy | direct | raw | unsigned deriving DecidableEq

def Rule.name : Rule → String
  | .copy => "copy"
  | .direct => "direct"
  | .raw => "raw"
  | .unsigned => "unsigned"

def rules : List Rule := [.copy,.direct,.raw,.unsigned]

def key (a b : Store) (r : Rule) := s!"{a.name}:{b.name}:{r.name}"

-- Keep the candidate function even if its preservation obligation is open.
inductive Evidence (P : Prop)
  | proven (proof : P)
  | missing
  | refuted (counterexample : ¬P)

structure Offer (a b : Store) where
  move : a.value.device.State → b.value.device.State
  proof : Evidence (∀ s, b.value.device.read (move s) = a.value.device.read s)

def certified {a b : Store} (t : Transfer a.value.device b.value.device) : Offer a b :=
  ⟨t.move,.proven t.preserves⟩

def offer : (a b : Store) → Rule → Option (Offer a b)
  | a,b,.copy => some (certified (copy a.value b.value))
  | .forward,.reverse,.direct => some (certified direct)
  | .forward,.reverse,.raw => some ⟨rawCopy,.refuted rawCopyInvalid⟩
  | a,b,.unsigned => some ⟨(copy a.value b.value).move,.missing⟩
  | _,_,_ => none

structure Choice (a b : Store) where
  rule : Rule
  transfer : Transfer a.value.device b.value.device
  registered : offer a b rule = some (certified transfer)

-- For these endpoints even a second proof cannot change a registered move.
theorem moveUnique (x y : Choice a b) (same : x.rule = y.rule) :
    x.transfer.move = y.transfer.move := by
  have eq := x.registered
  rw [same,y.registered] at eq
  exact congrArg Offer.move (Option.some.inj eq).symm

def lookup (a b : Store) (r : Rule) : Except String (Choice a b) :=
  match h : offer a b r with
  | none => .error "no applicable rule"
  | some ⟨_,.refuted _⟩ => .error s!"invalid transfer {key a b r}"
  | some ⟨_,.missing⟩ => .error s!"missing preservation proof {key a b r}"
  | some ⟨f,.proven p⟩ => .ok ⟨r,⟨f,p⟩,h⟩

inductive RequestMode
  | auto
  | manual (rule : Rule) (evidence : String)

-- No backtracking over implementations. An unresolved offer cannot win.
def choose (a b : Store) (pool : List Rule) (mode : RequestMode) :
    Except String (Choice a b) := do
  match mode with
  | .manual r evidence =>
    unless pool.contains r do throw "rule not enabled"
    unless evidence == key a b r do throw "evidence target mismatch"
    lookup a b r
  | .auto =>
    let hits := pool.eraseDups.filterMap fun r => (lookup a b r).toOption
    match hits with
    | [x] => return x
    | [] =>
      let reasons := pool.eraseDups.filterMap fun r =>
        match lookup a b r with
        | .error e => if (offer a b r).isSome then some e else none
        | .ok _ => none
      if reasons.isEmpty then throw "no applicable rule"
      throw (String.intercalate ", " reasons)
    | _ => throw s!"ambiguous transfers {String.intercalate "," (hits.map fun x => key a b x.rule)}"

def needed (c : Certificate) := c.verified.client.retry && c.target.first != c.target.second

-- No field for an alternative executable. The chosen witness determines it.
inductive Plan (c : Certificate) (a b : Store)
  | stay (h : needed c = false)
  | change (h : needed c = true) (chosen : Choice a b)

variable {c : Certificate} {a b : Store}

def Plan.device : Plan c a b → Storage.Verified
  | .stay _ => a.value
  | .change _ x => exchange a.value b.value x.transfer

def Plan.image (p : Plan c a b) : Image :=
  ⟨c,observe p.device.device c,client p.device c⟩

theorem sameRun (p q : Plan c a b) (h : Host) (xs : Records) :
    p.image.run h xs = q.image.run h xs :=
  interchangeable p.device q.device c h xs

theorem baseline (p : Plan c a b) (reg : Provider → Storage.Verified)
    (h : Host) (xs : Records) :
    p.image.run h xs = observe (deploy reg c).device c h xs :=
  interchangeable p.device (deploy reg c) c h xs

def solve (c : Certificate) (a b : Store) (pool : List Rule) (mode : RequestMode) :
    Except String (Plan c a b) := do
  if h : needed c then return .change h (← choose a b pool mode)
  else
    match mode with
    | .auto => return .stay (by simpa using h)
    | .manual .. => throw "unused transfer"

-- The single-rule path makes exactly the same selection as the explicit path.
theorem single {r : Rule} {x : Choice a b} (ok : lookup a b r = .ok x) :
    choose a b [r] .auto = .ok x ∧
    choose a b [r] (.manual r (key a b r)) = .ok x := by
  have one : [r].eraseDups = [r] := by rfl
  simp [choose, one, ok, Except.toOption]
  <;> rfl

open Research.K70.Rights

-- A deployment and its plan are sealed together before any external input.
structure Linked where
  ticket : Certificate
  first : Store
  second : Store
  bound : ticket.target = if first = second then fixed else switched
  plan : Plan ticket first second

inductive Stage
  | needGrant
  | needReply
  | finished (o : Observation)

def Linked.resume (l : Linked) (grant : Option Ticket) (host : Option Host)
    (xs : Records) : Except String Stage := do
  let some t := grant | return .needGrant
  unless t = ⟨l.ticket.target.key,.owner⟩ do throw "wrong authority"
  let some h := host | return .needReply
  return .finished (← l.plan.image.run h xs)

def parseRule (s : String) : Except String Rule :=
  match rules.find? (fun r => r.name == s) with
  | some r => .ok r
  | none => .error "unknown rule"

def options (args : List String) : Except String (RequestMode × List Rule) := do
  match args with
  | [] => return (.auto,[.copy])
  | "auto" :: rs => return (.auto, ← rs.mapM parseRule)
  | "manual" :: r :: k :: rs => return (.manual (← parseRule r) k, ← rs.mapM parseRule)
  | _ => throw "expected auto [RULE ...] or manual RULE EVIDENCE [RULE ...]"

def linkPlan (src first second : String) (args : List String) :
    Except String (Linked × RequestMode × List Rule) := do
  let a ← store first fixed.request
  let b ← store second fixed.request
  let target := if a = b then fixed else switched
  let c ← certify src target
  let c ← bindImage c (← parseClient.run src) target
  if bound : c.target = target then
    let (mode,pool) ← options args
    let p ← solve c a b pool mode
    return (⟨c,a,b,bound,p⟩,mode,pool)
  else throw "assignment mismatch"

def demo (src first second : String) (args : List String) (grant : Option Ticket)
    (host : Option Host) : Except String String := do
  let (l,mode,pool) ← linkPlan src first second args
  match ← l.resume grant host prior with
  | .needGrant =>
    match l.plan with
    | .stay _ => return "stay candidates=0 pending=grant"
    | .change _ x =>
      let n := match mode with | .auto => pool.eraseDups.length | .manual .. => 1
      return s!"transfer={key l.first l.second x.rule} candidates={n} pending=grant"
  | .needReply => return "pending=reply"
  | .finished o => return s!"{printReport o.receipt}\nsaved={display o.saved}"

end Yuta.K10.Storage.Completion
