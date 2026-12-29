import Yuta.Surface.WasmMemory.MultiSound

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows
namespace Coverage
open LinearIR.Rows.Multi

deriving instance DecidableEq for Pool.Root

structure Evidence (P : Prop) : Type where
  down : P

def need (p : Prop) [Decidable p] (reason : String) : Except String (Evidence (p)) :=
  if h : p then .ok ⟨h⟩ else .error reason

def allAt {α : Type} (xs : List α) (P : Nat → α → Prop)
    (f : ∀ i x, xs[i]? = some x → Except String (Evidence (P i x))) :
    Except String (Evidence (∀ i x, xs[i]? = some x → P i x)) :=
  match xs with
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let head ← f 0 x rfl
    let tail ← allAt xs (fun i => P (i+1)) (fun i y e => f (i+1) y e)
    return ⟨by
      intro i y e
      cases i with
      | zero => cases e; exact head.down
      | succ i => exact tail.down i y e⟩

def witness (info : IR.Info) (ms : List Phase) (d q off : Nat) :
    Except String (Evidence (∃ v j row i, Phase.active q v j row ∈ ms ∧ off = 8*(i+1) ∧
      (d,i+1) ∈ slots info v j ∧ i < row.length)) :=
  match ms with
  | [] => throw "field has no active row"
  | m::ms => do
    let i := off / 8 - 1
    match eq : m with
    | .active r v j row =>
      if h : r = q ∧ off = 8*(i+1) ∧ (d,i+1) ∈ slots info v j ∧ i < row.length then
        return ⟨v,j,row,i,by rw [← h.1,eq]; simp,h.2⟩
    | _ => pure ()
    let found ← witness info ms d q off
    return ⟨by
      obtain ⟨v,j,row,n,m,h⟩ := found.down
      exact ⟨v,j,row,n,List.mem_cons_of_mem _ m,h⟩⟩

def visible (info : IR.Info) (ms : List Phase) (fs : List (Nat × Nat × Nat × Option String)) :
    Except String (Evidence (∀ d r off k, fs.lookup d = some (r,off,k) →
      ∃ v j row i, Phase.active r v j row ∈ ms ∧ off = 8*(i+1) ∧
        (d,i+1) ∈ slots info v j ∧ i < row.length)) :=
  match fs with
  | [] => pure ⟨by simp⟩
  | (q,r,off,k)::fs => do
    let first ← witness info ms q r off
    let rest ← visible info ms fs
    return ⟨by
      intro d a b c h
      by_cases e : d = q
      · subst d; simp at h; obtain ⟨rfl,rfl,rfl⟩ := h; exact first.down
      · exact rest.down d a b c (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr e] using h)⟩

def avoid (ms : List Phase) (d : Nat) : Except String (Evidence (Multi.Avoid ms d)) :=
  match ms with
  | [] => pure ⟨by simp [Multi.Avoid]⟩
  | m::ms => do
    let tail ← avoid ms d
    match (dependent := true) m with
    | .target .. => throw "reserved closure"
    | .free => return ⟨by
        intro q mem; rcases List.mem_cons.mp mem with rfl|h
        · trivial
        · exact tail.down q h⟩
    | .pending r v _ | .active r v .. =>
      let h ← need (r ≠ d ∧ v ≠ d) "overwritten loan"
      return ⟨by
        intro q mem; rcases List.mem_cons.mp mem with rfl|a
        · exact h.down
        · exact tail.down q a⟩

def fresh (a : Facts) (d : Nat) : Except String (Evidence (FreshName a.roots d)) := do
  let h ← need (d ∉ a.roots.map Prod.fst) "overwritten root"
  return ⟨fun _ _ m e => h.down (e ▸ List.mem_map_of_mem (f := Prod.fst) m)⟩

theorem clear (d : Nat) : Multi.Clear [] d := by simp [Multi.Clear]

def checked (s : Test Facts) : Except String {b // s = .ok b} :=
  match s with
  | .ok b => .ok ⟨b,rfl⟩
  | .error r => .error s!"Pool {repr r}"

def synth (abi : Targets) (ts : Types) (fuel : Nat)
    (a : Facts) (ms : List Phase) (l : List Task) :
    Except String (Evidence (Multi.Program abi ts [] a ms l)) :=
  match fuel with
  | 0 => .error "fuel"
  | n+1 => do
    let vis ← visible ts.info ms a.fields
    let nd ← need (a.roots.map Prod.fst).Nodup "duplicate root"
    match (dependent := true) l with
    | [.last (.give _)] => return ⟨.done vis.down⟩
    | .ins (.set d (.make (.const j::xs) none))::tail =>
      let tag ← need (j < modulus) "large target"
      let size ← need (xs.length+1 < limit) "large closure"
      let b ← checked (scan ts a (.set d (.make (.const j::xs) none)))
      let next ← synth abi ts n b.val [.target d (word j) xs.length] tail
      return ⟨.closure vis.down nd.down (clear d) tag.down size.down b.property next.down⟩
    | .ins (.callPtr (d::ds) (.var r) [op])::tail =>
      match (dependent := true) ms with
      | [.target q j count] =>
        match root : a.roots.lookup q with
        | some (.closure row) =>
          let eq ← need (q = r ∧ count = row.length) "closure layout"
          let target ← need ((j,row.length) ∈ abi.unpack) "unpack target"
          let b ← checked (scan ts a (.callPtr (d::ds) (.var q) [op]))
          let dest ← need (Multi.attach (d::ds) row (a.roots.filter (·.1 != q)) =
            some b.val.roots) "capture destinations"
          let next ← synth abi ts n b.val [] tail
          return ⟨by
            rw [← eq.down.1,eq.down.2]
            exact .ptr (by rw [← eq.down.2]; exact vis.down) nd.down root target.down (fun q _ => clear q)
              dest.down b.property next.down⟩
        | _ => throw "missing closure"
      | _ => throw "unknown indirect target"
    | .ins (.set d (.make (.const j::xs) key))::tail =>
      let tag ← need (j < modulus) "large tag"
      let size ← need (xs.length+1 < limit) "large cell"
      let b ← checked (scan ts a (.set d (.make (.const j::xs) key)))
      let next ← synth abi ts n b.val [] tail
      return ⟨.make vis.down nd.down (clear d) tag.down size.down b.property next.down⟩
    | .ins (.set v (.tag (.var r)))::tail =>
      match root : a.roots.lookup r with
      | some (.cell key) =>
        match shape : ts.defs.lookup key with
        | some rows =>
          let av ← avoid ms v
          let fr ← fresh a v
          let ne ← need (r ≠ v) "tag alias"
          let b ← checked (scan ts a (.set v (.tag (.var r))))
          let next ← synth abi ts n b.val (.pending r v rows::ms) tail
          return ⟨.tag vis.down nd.down root shape (clear v) av.down fr.down
            ne.down b.property next.down⟩
        | _ => throw "unknown type"
      | _ => throw "shared tag or non-cell"
    | [.last (.switch (.var v) cs)] =>
      match (dependent := true) ms with
      | .pending r w rows::rest =>
        let same ← need (w = v) "different pending tag"
        let av ← avoid rest w
        let size ← need (cs.length = rows.length) "arm count"
        let arms ← allAt cs (fun j block => ∀ row b, rows[j]? = some row →
          Pool.arm ts a (.var w) cs.length j = .ok b →
          Multi.Program abi ts [] b (.active r w j row::rest) (tasks block)) fun j block _ => do
            match hit : rows[j]? with
            | none => throw "missing row"
            | some row =>
              let b ← checked (Pool.arm ts a (.var w) cs.length j)
              let next ← synth abi ts n b.val (.active r w j row::rest) (tasks block)
              return ⟨by
                intro k z hk hz
                rw [hit] at hk; rw [b.property] at hz
                cases hk; cases hz; exact next.down⟩
        return ⟨by
          rw [← same.down]
          exact .branch vis.down av.down size.down fun j row block b h m e =>
            arms.down j block m row b h e⟩
      | _ => throw "switch without pending tag"
    | .ins (.set d (.load (.var r) off))::tail =>
      match (dependent := true) ms with
      | .active q v j row::rest =>
        if q ≠ r then
          let shifted ← synth abi ts n a (rest ++ [.active q v j row])
            (.ins (.set d (.load (.var r) off))::tail)
          return ⟨.reorder vis.down (by rw [← List.singleton_append]; exact List.perm_append_comm) shifted.down⟩
        let i := off/8-1
        let same ← need (q = r ∧ off = 8*(i+1)) "different row or offset"
        let fr ← fresh a d
        let ne ← need (q ≠ d) "load alias"
        let av ← avoid rest d
        match kind : row[i]? with
        | none => throw "field index"
        | some k =>
          let field ← need (a.fields.lookup d = some (q,8*(i+1),k)) "field mismatch"
          let decl ← need ((d,i+1) ∈ slots ts.info v j) "undeclared field"
          let b ← checked (scan ts a (.set d (.load (.var q) (8*(i+1)))))
          let next ← synth abi ts n b.val (.active q v j (row.set i none)::rest) tail
          return ⟨by
            have eq := same.down.2
            change off = 8*(i+1) at eq
            rw [← same.down.1,eq]
            exact .load vis.down av.down (clear d) field.down kind decl.down fr.down
              ne.down b.property next.down⟩
      | _ => throw "load without active row"
    | .ins (.call ds id args)::tail =>
      match decl : ts.fns[id]?.join with
      | none => throw "ordinary callee"
      | some sig =>
        let target ← need ((id,sig.args.map Multi.erased,sig.result.map Multi.erased) ∈ abi.direct) "target"
        let t ← checked (move ts.defs a sig.args args)
        let b ← checked (scan ts a (.call ds id args))
        let dest ← need (Multi.attach ds sig.result t.val.roots = some b.val.roots) "destinations"
        let next ← synth abi ts n b.val [] tail
        return ⟨.direct vis.down nd.down decl target.down t.property (fun q _ => clear q) dest.down b.property next.down⟩
    | .ins (.set d (.bin op x y))::tail =>
      let ok ← need (a.scalar x = true ∧ a.scalar y = true) "non-scalar bin"
      let av ← avoid ms d
      let fr ← fresh a d
      let next ← synth abi ts n a ms tail
      return ⟨.bin vis.down (clear d) av.down fr.down
        (by simp [scan,ok.down.1,ok.down.2]; rfl) next.down⟩
    | .ins (.switch ..)::_ => throw "inner switch"
    | .ins (.callPtr ..)::_ => throw "indirect"
    | .last (.again _)::_ => throw "again"
    | .last (.call ..)::_ => throw "tail call"
    | _ => throw "other instruction"

def targets (ts : Types) : Targets := {
  unpack := ts.captures.toList.zipIdx.filterMap fun (entry,i) =>
    entry.map fun row => (word i,row.length)
  direct := ts.fns.toList.zipIdx.filterMap fun (entry,i) =>
    entry.map fun sig => (i,sig.args.map Multi.erased,sig.result.map Multi.erased) }

def classify (ts : Types) (id : Nat) (f : Body) : Except String Unit := do
  let some sig := ts.fns[id]?.join | throw "no ownership candidate"
  let _ ← (localPlan ts id f sig).mapError fun r => s!"localPlan {repr r}"
  let a ← checked (Facts.bindRow {} (List.range f.params) sig.args)
  let _ ← synth (targets ts) ts 128 a.val [] (tasks (f.code,f.last))
  return ()

end Coverage
