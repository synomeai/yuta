import K10.RetryHost
namespace Yuta.K10.Retry

def fixed : Deployment := ⟨⟨17,600⟩,⟨3,42,5,7⟩,.blue,.blue,none,true⟩
def switched : Deployment := {fixed with second := .green, transfer := some (expected fixed)}

def scenario : String → Except String Deployment
  | "same" => .ok fixed
  | "move" => .ok switched
  | "drop" => .ok {switched with transfer := none}
  | _ => .error "expected same, move or drop"

def reply : String → Except String Reply
  | "ok" => .ok .accepted
  | "reject" => .ok .refused
  | "lost" => .ok .lost
  | _ => .error "expected ok, reject or lost"

def scripted (a b : Reply) : Host := fun _ i _ => if i = 0 then a else b

def launch (src : String) (d : Deployment) (host : Host) : Except String Report := do
  let cert ← certify src d
  let proposed ← parseClient.run src
  let image ← bindImage cert proposed d
  execute image host

def printReport (r : Report) : String :=
  let lines := r.trace.map fun e =>
    let service := match e.provider with | .blue => "blue" | .green => "green"
    let status := match e.reply with
      | .accepted => "accepted"
      | .refused => "refused"
      | .lost => "unknown (ack lost)"
    s!"{service} request={e.request.id} content={e.request.content} {status}"
  let ticket := match r.held with
    | some k => s!"returned(address={k.address}, epoch={k.epoch})"
    | none => "none"
  String.intercalate "\n" (lines ++ [s!"ticket={ticket}",
    s!"host audit: epoch={r.epoch} writes={r.journal.length}"])

def demo (src : String) (args : List String) : Except String String := do
  match args with
  | ["check",mode] =>
    let cert ← certify src (← scenario mode)
    return s!"checked Impl.{cert.verified.client.label}.deliver"
  | ["run",mode,a,b] =>
    let host := scripted (← reply a) (← reply b)
    return printReport (← launch src (← scenario mode) host)
  | _ => throw "expected check MODE or run MODE FIRST SECOND"

end Yuta.K10.Retry
