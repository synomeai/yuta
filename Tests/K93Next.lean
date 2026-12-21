import K93.Boundary
namespace Yuta.K93.NextTests
open K92 K92.Examples K93.Examples Contract
def ok (x : Except ε α) := match x with | .ok _ => true | _ => false
def err (x : Except ε α) := match x with | .ok _ => none | .error e => some e
def certified (b : Bool) (x : Except ε Val) := match x with
  | .ok (.tag 0 [.tag j [],.empty]) => j == b.toNat
  | _ => false
#guard ok (check pub spec)
#guard ok (check pub (consumer true))
#guard ok (standalone (clientOf true))
#guard err (check pub (.lam .once .linear spec (useBody true (evidence true)))) == some .mismatch
#guard ok (check pub plain)
#guard ok (check pub Contract.reverse)
#guard err (check pub broken) == some .mismatch
#guard err (check pub stale) == some .mismatch
#guard ok (check (pub ++ [optionD]) boxed)
#guard ok (build providers)
#guard [41,42,43].all fun i => [false,true].all fun b =>
  certified b (K93.execute providers (clientOf b) (pick i).binding [])
#guard ok (exchange (providers.take 2) (providers.drop 2) (clientOf true) (pick 41) (pick 43))
end Yuta.K93.NextTests

namespace Yuta.K93.NextTests
open K92 K92.Examples K93.Examples Contract Boundary
#guard ok (check resources consume)
#guard ok (check resources (bindTwo joined))
#guard err (check resources (bindOne aliased)) == some .usage
#guard err (check resources stash) == some .capture
#guard err (check resources (.lam .once .reuse token (.v 0))) == some .capture
#guard ok (assemble twins two keys [])
#guard err (launch twins two keys [] world (fun _ => some [same])) == some (.busy same)
-- The host must account for all grants: empty declarations cannot detect aliasing.
#guard ok (launch twins two keys [] world (fun _ => some []))
#guard ok (check indexed (worlds (transfer (.v 1) (.v 1))))
#guard err (check indexed (worlds (transfer (.v 1) (.v 0)))) == some .mismatch
#guard ok (check indexed (transfer (bit true) (.app neg (bit false))))
#guard err (check indexed (transfer (bit true) (bit false))) == some .mismatch
-- Host-side aliasing before checking is possible. An index is not a freshness proof.
#guard ok (check indexed (plug indexed [bit true,bit true] (transfer (.v 1) (.v 0))))
#guard ok (check pub stage)
#guard ok (standalone pipeline)
#guard [41,42,43].all fun i => certified false (K93.execute providers pipeline (pick i).binding [])
#guard ok (exchange (providers.take 2) (providers.drop 2) pipeline (pick 41) (pick 43))
def agree (e : K92.Env) (p : T) : Bool :=
  let fused := plug e [p] combined
  let staged := plug e [plug e [p] (useSpec true)] invertResult
  let applied := T.app stage (.app (consumer true) p)
  fused == staged && ok (equal e 160 fused applied) &&
    [fused,staged,applied].all fun t =>
      match check e t with
      | .error _ => false
      | .ok z => ok (equal e 160 z.ty (output false)) && certified false (run 160 [] z.ir)
#guard agree pub plain
#guard agree pub Contract.reverse
#guard agree (pub ++ [optionD]) boxed
#guard err (check pub (.lam .once .reuse spec (.v 0))) == some .capture
end Yuta.K93.NextTests

namespace Yuta.K93.NextTests
open K92 K92.Examples K93.Examples Contract Boundary
-- A single unpack permits many calls without making the whole package copyable.
def both := T.sigma .linear .linear (output false) (output true)
def cert (b : Bool) := T.pack (output b) (restore (.v 3) (.v 1) (bit b))
  (.app (.v 0) (bit b))
def batch : Client := {clientOf true with
  result := both, body := unpack both (.pack both (cert false) (cert true))}
#guard ok (standalone batch)
#guard [41,42,43].all fun i =>
  match K93.execute providers batch (pick i).binding [] with
  | .ok (.tag 0 [.tag 0 [.tag 0 [],.empty],.tag 0 [.tag 1 [],.empty]]) => true
  | _ => false
-- A ghost proof can be checked and erased, but cannot drive a live case split.
def leak : Client := {clientOf true with result := B, body := unpack B (.elim 1 false (.app (.v 0) (bit true)) B [bit true])}
#guard err (standalone leak) == some (.kernel .usage)
#guard err (standalone {pipeline with body := useSpec true}) == some (.kernel .mismatch)
#guard err (exchange (providers.take 2) [(44,packageOf stale)] pipeline (pick 41) (pick 44)) ==
  some (.kernel .mismatch)
#guard certified false (K93.execute ((11,noise)::providers) pipeline (pick 43).binding [])
-- Compare definition references after relocation before and after substitution.
def moved (t : T) := relocate [some 1,some 2,some 3] t
#guard (match moved combined, moved boxed, moved (plug (pub ++ [optionD]) [boxed] combined) with
  | .ok u,.ok p,.ok v => plug ([number] ++ pub ++ [optionD]) [p] u == v
  | _,_,_ => false)
-- Same operations, different valid evidence (a beta-expanded proof).
def alt := bundle B (direct 0) (direct 0)
  (.app (.lam .once .linear (plug pub [B,direct 0,direct 0] lawTy) (.v 0))
    (proveLaw (direct 0) (direct 0)))
#guard (match check pub plain, check pub alt with
  | .ok x,.ok y => x.ir == y.ir
  | _,_ => false)
#guard ok (exchange providers [(45,packageOf alt)] pipeline (pick 41) (pick 45))
end Yuta.K93.NextTests
