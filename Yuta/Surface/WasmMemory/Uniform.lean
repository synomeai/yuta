import Yuta.Surface.WasmMemory.Failure

namespace Surface.Wasm.Memory.Path
open Pool

-- Compare every scalar observation (including prefixes with no terminal
-- log) with every openCell, including the one emitted for a closure.
def NoMixed (ts : Types) (f : Body) (sig : Signature) (logs : List (List Event)) :=
  ∀ a v r k, At ts f sig a (.ins (.set v (.tag (.var r)))::k) →
    a.scalar (.var r) = true → ∀ es ∈ logs, ∀ site, Event.openCell site ∈ es →
      ¬ (site.tag = v ∧ site.root = r)

theorem uniform_of_noMixed {ts : Types} {f : Body} {sig : Signature} {cert : Certificate}
    (ok : NoMixed ts f sig cert.logs) : UniformSites ts f sig cert.plan := by
  intro a v r k at_ scalar
  have eq : cert.plan.sites.find? (fun site => site.tag == v && site.root == r) = none := by
    apply List.find?_eq_none.mpr
    intro site mem
    obtain ⟨es,m,h⟩ := cert.covered site mem
    simpa using ok a v r k at_ scalar es m site h
  simp [widths,eq]

def isolated (plan : PoolPlan) (a : Facts) (v r : Nat) :=
  !a.scalar (.var r) || !plan.sites.any (fun x => x.tag == v && x.root == r)

-- This is a separate check, not a change to Pool. Exhaustion rejects.
def checkSites (ts : Types) (plan : PoolPlan) : Nat → Facts → List Task → Bool
  | 0,_,_ => false
  | n+1,a,k =>
    match k with
    | .ins (.switch w cs ds)::rest =>
      cs.zipIdx.all fun ((code,ys),j) =>
        match Pool.arm ts a w cs.length j with
        | .ok b => checkSites ts plan n b (code.map Task.ins ++ .join ds ys :: rest)
        | .error _ => false
    | .ins i::rest =>
      (match i with
       | .set v (.tag (.var r)) => isolated plan a v r
       | _ => true) &&
      match scan ts a i with
      | .ok b => checkSites ts plan n b rest
      | .error _ => false
    | .join ds xs::rest =>
      match rename ts a ds xs with
      | .ok b => checkSites ts plan n b rest
      | .error _ => false
    | [.last (.switch w cs)] =>
      cs.zipIdx.all fun (block,j) =>
        match Pool.arm ts a w cs.length j with
        | .ok b => checkSites ts plan n b (tasks block)
        | .error _ => false
    | _ => true

def checkBody (ts : Types) (f : Body) (sig : Signature) (plan : PoolPlan) (fuel : Nat) :=
  match Facts.bindRow {} (List.range f.params) sig.args with
  | .ok a => checkSites ts plan fuel a (tasks (f.code,f.last))
  | .error _ => false

variable {ts : Types} {f : Body} {sig : Signature} {plan : PoolPlan} {fuel : Nat}

theorem check_reaches (h : checkBody ts f sig plan fuel = true)
    {a k} (d : At ts f sig a k) : ∃ n, checkSites ts plan n a k = true := by
  induction d with
  | start e => exact ⟨fuel,by simpa [checkBody,e] using h⟩
  | atom prev e ih =>
    obtain ⟨_|n,q⟩ := ih
    · contradiction
    rename_i a k i b
    cases i with
    | switch => contradiction
    | set | call | callPtr =>
      refine ⟨n,?_⟩
      simp only [checkSites,Bool.and_eq_true,e] at q
      exact q.2
  | choose prev hit e ih =>
    obtain ⟨_|n,q⟩ := ih
    · contradiction
    simp only [checkSites] at q
    rename_i a k w cs ds j code ys b
    have u := List.all_eq_true.mp q ((code,ys),j) (List.mem_zipIdx_iff_getElem?.mpr hit)
    exact ⟨n,by simpa only [e] using u⟩
  | join prev e ih =>
    obtain ⟨_|n,q⟩ := ih
    · contradiction
    exact ⟨n,by simpa only [checkSites,e] using q⟩
  | endCase prev hit e ih =>
    obtain ⟨_|n,q⟩ := ih
    · contradiction
    simp only [checkSites] at q
    rename_i a w cs j block b
    have u := List.all_eq_true.mp q (block,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
    exact ⟨n,by simpa only [e] using u⟩

theorem check_uniform (h : checkBody ts f sig plan fuel = true) : UniformSites ts f sig plan := by
  intro a v r k d scalar
  obtain ⟨_|n,q⟩ := check_reaches h d
  · contradiction
  simp only [checkSites,Bool.and_eq_true,isolated,scalar] at q
  have eq : plan.sites.find? (fun site => site.tag == v && site.root == r) = none := by
    apply List.find?_eq_none.mpr
    intro x m hit
    have : plan.sites.any (fun site => site.tag == v && site.root == r) = true :=
      List.any_eq_true.mpr ⟨x,m,hit⟩
    simp [this] at q
  simp [widths,eq]

end Surface.Wasm.Memory.Path
