import Foundations.F9

namespace Yuta.F10
open Research K76 K84 K81.Ticket K10 K10.Retry K10.Storage F8

-- The verified client is independent of provider, placement and initial state.
structure Linked where
  client : Retry.Verified
  binding : Binding

structure Placed (p : Linked) where
  need : Need
  site : p.binding.site = need.site
  request : Request

structure Boot {p : Linked} (d : Placed p) where
  state : p.binding.device.State
  data : p.binding.device.read state = d.need.initial
  ledger : Ledger
  key : ledger.key = d.need.key
  valid : Inv (Shares.empty : Shares.Part 1) (.boundary (.held 0)) ledger

variable {p : Linked} {d : Placed p}

def close (boot : Boot d) : Env d.need :=
  ⟨p.binding,d.site,boot.state,boot.data,boot.ledger,boot.key,boot.valid⟩

-- The authority supplies a boot resource, not a statement of its type.
-- State passing is essential: an external issuer must serialize the pool.
abbrev Pool (d : Placed p) := Option (Boot d)

def acquire (pool : Pool d) : Option (Boot d × Pool d) :=
  pool.map fun b => (b,none)

theorem singleUse (pool : Pool d) :
    (acquire pool).bind (fun out => acquire out.2) = none := by
  cases pool <;> rfl

-- Reusing the old snapshot instead of threading the residual pool
-- allocates the very same key twice.
def staleFork (pool : Pool d) := do
  let (a,_) ← acquire pool
  let (b,_) ← acquire pool
  return (a.ledger.key,b.ledger.key)

theorem replay (b : Boot d) :
    staleFork (some b) = some (d.need.key,d.need.key) := by
  simp [staleFork,acquire,b.key]

-- Feed the imported state into the same handler used by K10.3.
def runAt (boot : Boot d) (policy : Nat → Bool) :=
  run (attach p.binding.device d.request (machine policy))
    (lowered p.client.client) (boot.ledger,boot.state)

theorem safe (boot : Boot d) (policy : Nat → Bool) :
    ∃ tr z final saved, runAt boot policy = some (tr,(z,final),saved) ∧
      Inv (Shares.empty : Shares.Part 1) (.boundary z.1) final ∧
      final.key.address = d.need.key.address ∧
      p.binding.device.read saved =
        d.need.initial ++ writes d.request (tr.filterMap id) := by
  obtain ⟨tr,z,last,e,_,inv,a⟩ := preserved p.client policy _ boot.valid
  refine ⟨tr,z,last,applyAll p.binding.device d.request boot.state (tr.filterMap id),?_,inv,
    a.trans (congrArg (·.address) boot.key),?_⟩
  · unfold runAt
    rw [coupled]
    unfold runClient at e
    rw [e]; rfl
  · rw [prefixRead p.binding.law,boot.data]

-- One-shot packaging and staged supply give the same run, without
-- eliminating the runtime binding or recreating the initial state.
abbrev Package := Σ p : Linked, Σ d : Placed p, Boot d

def whole (pkg : Package) (policy : Nat → Bool) :=
  (runAt pkg.2.2 policy).map fun (t,z,s) => (t,z,pkg.1.binding.device.read s)

def launch (pool : Pool d) (policy : Nat → Bool) :=
  (acquire pool).bind fun (b,rest) =>
    (whole ⟨p,d,b⟩ policy).map fun result => (result,rest)

theorem staged (b : Boot d) (policy : Nat → Bool) :
    launch (some b) policy =
      (whole ⟨p,d,b⟩ policy).map (fun x => (x,none)) := rfl

-- A missing resource never triggers a synthetic boot.
example (policy : Nat → Bool) : launch (none : Pool d) policy = none := rfl

end Yuta.F10

namespace Yuta.F10
-- A client can be linked with no live pool. A mismatch is exposed before
-- running, even if the implementation and data happen to be identical.
theorem wrongSite {p : Linked} (n : F8.Need) (h : p.binding.site ≠ n.site) :
    ¬ ∃ d : Placed p, d.need = n := by
  rintro ⟨d,rfl⟩
  exact h d.site

theorem wrongKey {p : Linked} {d : Placed p} {k : Research.K70.Rights.Key}
    (stale : k ≠ d.need.key) : ¬ ∃ b : Boot d, b.ledger.key = k := by
  rintro ⟨b,rfl⟩
  exact stale b.key
end Yuta.F10
