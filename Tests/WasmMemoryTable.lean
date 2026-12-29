import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.Composition
import Yuta.Surface.WasmMemory.Branches

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace Coverage

def worker (w : Workers) (i : Nat) (sig : Signature) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (∃ cert a,
      localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
      Populated (w.types i) (w.body i) sig ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))) := do
  let f := w.body i
  match acc : localPlan (w.types i) i (w.body i) sig with
  | .error e => throw s!"localPlan {repr e}"
  | .ok cert =>
    let plan ← need ((w.ctx i).plan.sites = cert.plan.sites) "sites"
    let pop ← need (nonemptyBranches 128 (tasks (f.code,f.last)) = true) "branches"
    let a ← checked (Facts.bindRow {} (w.params i) sig.args)
    let dest ← need (attach (w.params i) sig.args [] = some a.val.roots) "entry roots"
    let code ← synth w.abi (w.types i) (env i) 128 a.val [] (tasks (f.code,f.last))
    return ⟨cert,a.val,acc,congrArg PoolPlan.mk plan.down,populated_of_check pop.down,
      a.property,dest.down,code.down⟩

def checkedWorkers (w : Workers) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (w.CheckedFor env)) := do
  let table ← allAt w.fns.toList (fun i sg => ∀ sig, sg = some sig →
    ∃ cert a, localPlan (w.types i) i (w.body i) sig = .ok cert ∧
      (w.ctx i).plan = cert.plan ∧ Populated (w.types i) (w.body i) sig ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))
    fun i sg _ => do
      match (dependent := true) sg with
      | none => return ⟨by simp⟩
      | some sig =>
        let ok ← worker w i sig env
        return ⟨by intro sg eq; cases eq; exact ok.down⟩
  return ⟨⟨by
    intro i sig hit
    cases e : w.fns[i]? with
    | none => rw [e] at hit; contradiction
    | some sg => exact table.down i sg (by simpa using e) sig (by rwa [e] at hit)⟩⟩

def checkedUnpack (p : UnpackTable) (abi : Targets) : Except String (Evidence (p.Valid abi)) := do
  let check ← allAt p.infos.toList (fun i info => ∀ f, p.bodies[i]? = some f →
    info.unpack = true → checkUnpack f info.sig = true) fun i info _ => do
    match hit : p.bodies[i]? with
    | none => return ⟨by intro f e; rw [hit] at e; contradiction⟩
    | some f =>
      let ok ← need (info.unpack = true → checkUnpack f info.sig = true) "invalid unpack"
      return ⟨by intro b e; rw [hit] at e; cases e; exact ok.down⟩
  let targets ← allAt abi.unpack (fun _ jn => ∃ f info,
    jn.1.val < limit ∧ p.bodies[jn.1.val]? = some f ∧ p.infos[jn.1.val]? = some info ∧
    info.unpack = true ∧ Deep.Check.locals f = true ∧ jn.2 = info.sig.captures.length)
    fun _ jn _ => do
      let j := jn.1.val
      match a : p.bodies[j]?, b : p.infos[j]? with
      | some f, some info =>
        let ok ← need (j < limit ∧ info.unpack = true ∧ Deep.Check.locals f = true ∧
          jn.2 = info.sig.captures.length) "capture layout"
        return ⟨f,info,ok.down.1,a,b,ok.down.2⟩
      | _,_ => throw "missing unpack target"
  return ⟨⟨fun i f info a b => check.down i info (by simpa using b) f a,by
    intro j n m
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
    exact targets.down i _ h⟩⟩

end Coverage
