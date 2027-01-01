import Std.Data.HashSet
import Yuta.Surface_PoolSyntax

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
  do
    let e ← go xs 0 (by simp)
    return ⟨by simpa using e.down⟩
where
  go (ys : List α) (base : Nat)
      (atBase : ∀ i, ys[i]? = xs[base+i]?) :
      Except String (Evidence (∀ i x, ys[i]? = some x → P (base+i) x)) :=
    match ys with
    | [] => pure ⟨by simp⟩
    | x::ys => do
      let head ← f base x (by simpa using (atBase 0).symm)
      let tail ← go ys (base+1) (by
        intro i
        rw [show base+1+i = base+(i+1) by omega]
        exact atBase (i+1))
      return ⟨by
        intro i y e
        cases i with
        | zero => cases e; exact head.down
        | succ i =>
          rw [show base+i.succ = base+1+i by omega]
          exact tail.down i y e⟩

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
    | .target r .. =>
      let h ← need (r ≠ d) "closure overwritten"
      return ⟨by
        intro q mem; rcases List.mem_cons.mp mem with rfl|a
        · exact h.down
        · exact tail.down q a⟩
    | .memo r _ v | .pending r v _ | .active r v .. =>
      let h ← need (r ≠ d ∧ v ≠ d) "overwritten loan"
      return ⟨by
        intro q mem; rcases List.mem_cons.mp mem with rfl|a
        · exact h.down
        · exact tail.down q a⟩

def fresh (a : Facts) (d : Nat) : Except String (Evidence (FreshName a.roots d)) := do
  let h ← need (d ∉ a.roots.map Prod.fst) "overwritten root"
  return ⟨fun _ _ m e => h.down (e ▸ List.mem_map_of_mem (f := Prod.fst) m)⟩

def clear (Γ : Multi.Env) (d : Nat) : Except String (Evidence (Clear Γ d)) := do
  let ok ← need (d ∉ Γ.map Prod.fst) "shared local overwritten"
  return ⟨fun _ _ m e => ok.down (e ▸ List.mem_map_of_mem (f := Prod.fst) m)⟩

def clearAll (Γ : Multi.Env) (ds : List Nat) : Except String (Evidence (∀ d ∈ ds, Clear Γ d)) := do
  let ok ← allAt ds (fun _ d => Clear Γ d) (fun _ d _ => clear Γ d)
  return ⟨by
    intro d m; obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
    exact ok.down i d h⟩

def checked (s : Test Facts) : Except String {b // s = .ok b} :=
  match s with
  | .ok b => .ok ⟨b,rfl⟩
  | .error r => .error s!"Pool {repr r}"

local instance : LawfulBEq Operand where
  rfl := by intro a; cases a <;> simp [BEq.beq,instBEqOperand.beq]
  eq_of_beq := by intro a b; cases a <;> cases b <;> simp [BEq.beq,instBEqOperand.beq]

def checkPlain (ms : List Phase) (w : Operand) : Except String (Evidence (Plain ms w)) :=
  match w with
  | .const _ => .ok ⟨trivial⟩
  | .var v => avoid ms v

theorem of_check {P : Prop} (x : Except String (Evidence P)) (ok : x.isOk = true) : P := by
  cases x with
  | ok h => exact h.down
  | error => contradiction

deriving instance DecidableEq for Phase

def remember (Γ : Multi.Env) (d : Nat) (xs : List Operand) :
    Nat → {ms // Notes Γ d xs ms}
  | 0 => ⟨[],.nil⟩
  | i+1 =>
    let tail := remember Γ d xs i
    match h : xs[i]? with
    | some (.var src) =>
      match Γ.lookup src with
      | some key =>
        if m : (src,key) ∈ Γ then ⟨_,.cons m h tail.property⟩ else tail
      | none => tail
    | _ => tail

def learn (Γ : Multi.Env) (ms : List Phase) (r i d : Nat) (k : Option String) :
    {Δ // Learn Γ ms r i d k Δ} :=
  match k with
  | some _ => ⟨_,.skip⟩
  | none =>
    match ms.find? (fun p => match p with
      | .memo q j _ => q == r && j == i
      | _ => false) with
    | some (.memo _ _ src) =>
      match Γ.lookup src with
      | some key =>
        if h : (src,key) ∈ Γ ∧ Phase.memo r i src ∈ ms then
          ⟨_,.shared h.1 h.2⟩ else ⟨_,.skip⟩
      | none => ⟨_,.skip⟩
    | _ => ⟨_,.skip⟩

-- A fragment consumes just its own instructions. Its proof can be
-- plugged into any continuation checked at the agreed exit state.
deriving instance DecidableEq for Facts
abbrev ExitState := Multi.Env × Facts × List Phase

structure Summary (P : Option ExitState → Prop) where
  out : Option ExitState
  plug : P out

def After (abi : Targets) (ts : Types) (suffix : List Task) : Option ExitState → Prop
  | none => suffix = []
  | some (Γ,a,ms) => Multi.Program abi ts Γ a ms suffix

abbrev Piece (abi : Targets) (ts : Types) (Γ : Multi.Env) (a : Facts) (ms : List Phase)
    (l : List Task) := Summary (fun o => ∀ suffix, After abi ts suffix o →
      Multi.Program abi ts Γ a ms (l ++ suffix))

-- A repeated pairwise test at every instruction was cubic on a long
-- sequence of constructors. Keep the proof, index the names once per scan.
def distinctRoots (xs : List Nat) (seen : Std.HashSet Nat := ∅) :
    Except String (Evidence (xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen)) :=
  match xs with
  | [] => .ok ⟨by simp⟩
  | x::tail => do
    if mem : x ∈ seen then throw "duplicate root"
    else
      let rest ← distinctRoots tail (seen.insert x)
      return ⟨by
        obtain ⟨nd,fresh⟩ := rest.down
        refine ⟨List.nodup_cons.mpr ⟨fun m => fresh x m (by simp),nd⟩,?_⟩
        intro q h
        rcases List.mem_cons.mp h with rfl|m
        · exact mem
        · exact fun a => fresh q m (Std.HashSet.mem_insert.mpr (.inr a))⟩

-- Avoid allocating a hash table for the usual small live set.
def rootNames (xs : List Nat) : Except String (Evidence xs.Nodup) := do
  if xs.length ≤ 8 then need xs.Nodup "duplicate root"
  else
    let unique ← distinctRoots xs
    return ⟨unique.down.1⟩

def fragment (abi : Targets) (ts : Types) (Γ : Multi.Env) (fuel : Nat)
    (a : Facts) (ms : List Phase) (l : List Task) :
    Except String (Piece abi ts Γ a ms l) :=
  match fuel with
  | 0 => .error "fuel"
  | n+1 => do
    let vis ← visible ts.info ms a.fields
    let nd ← rootNames (a.roots.map Prod.fst)
    match (dependent := true) l with
    | [] => return ⟨some (Γ,a,ms),fun _ h => h⟩
    | [.last (.give _)] => return ⟨none,fun suf (post : suf = []) => by subst suf; exact .done vis.down nd.down⟩
    | [.last (.again _)] => return ⟨none,fun suf (post : suf = []) => by subst suf; exact .again vis.down nd.down⟩
    | [.last (.call ..)] => return ⟨none,fun suf (post : suf = []) => by subst suf; exact .tail vis.down nd.down⟩
    | .join ds args::tail =>
      let av ← allAt ds (fun _ d => Avoid ms d) (fun _ d _ => avoid ms d)
      let fr ← need (∀ d ∈ ds, d ∉ a.roots.map Prod.fst) "join overwrites root"
      let ne ← allAt ds (fun _ d => Operand.var d ∉ args)
        (fun _ d _ => need (Operand.var d ∉ args) "join alias")
      let b ← checked (rename ts a ds args)
      let clean ← clearAll Γ ds
      let next ← fragment abi ts Γ n b.val (renameTargets ms ds args) tail
      return ⟨next.out,fun suf post => .join vis.down (by
        intro d m; obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
        exact av.down i d h) clean.down fr.down (by
          intro d m; obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
          exact ne.down i d h) nd.down b.property (next.plug suf post)⟩
    | .ins (.set d (.make (.const j::xs) none))::tail =>
      let clean ← clear Γ d
      let decl ← need ((word j,xs.length) ∈ abi.unpack) "unpack target"
      let tag ← need (j < modulus) "large target"
      let size ← need (xs.length+1 < limit) "large closure"
      let b ← checked (scan ts a (.set d (.make (.const j::xs) none)))
      let next ← fragment abi ts Γ n b.val [.target d abi.unpack xs.length] tail
      return ⟨next.out,fun suf post => .closure vis.down nd.down clean.down tag.down size.down b.property decl.down (next.plug suf post)⟩
    | .ins (.callPtr (d::ds) (.var r) [op])::tail =>
      match (dependent := true) ms with
      | .target q table count::rest =>
        match root : a.roots.lookup q with
        | some (.closure row) =>
          let eq ← need (q = r ∧ count = row.length) "closure layout"
          let tableEq ← need (table = abi.unpack) "wrong table"
          let clean ← clearAll Γ (d::ds)
          let b ← checked (scan ts a (.callPtr (d::ds) (.var q) [op]))
          let dest ← need (Multi.attach (d::ds) row (a.roots.filter (·.1 != q)) =
            some b.val.roots) "capture destinations"
          let next ← fragment abi ts Γ n b.val [] tail
          return ⟨next.out,fun suf post => by
            rw [← eq.down.1,eq.down.2,tableEq.down]
            exact .ptr (by rw [← eq.down.2,← tableEq.down]; exact vis.down) nd.down root clean.down
              dest.down b.property (next.plug suf post)⟩
        | _ => throw "missing closure"
      | _ => throw "unknown indirect target"
    | .ins (.set d (.make (.const j::xs) key))::tail =>
      let clean ← clear Γ d
      let tag ← need (j < modulus) "large tag"
      let size ← need (xs.length+1 < limit) "large cell"
      let b ← checked (scan ts a (.set d (.make (.const j::xs) key)))
      let notes := remember Γ d xs xs.length
      let next ← fragment abi ts Γ n b.val notes.val tail
      return ⟨next.out,fun suf post => .make vis.down nd.down clean.down tag.down size.down b.property notes.property (next.plug suf post)⟩
    | .ins (.set v (.tag (.var r)))::tail =>
      match root : a.roots.lookup r with
      | some (.cell key) =>
        match shape : ts.defs.lookup key with
        | some rows =>
          let clean ← clear Γ v
          let av ← avoid ms v
          let fr ← fresh a v
          let ne ← need (r ≠ v) "tag alias"
          let b ← checked (scan ts a (.set v (.tag (.var r))))
          let next ← fragment abi ts Γ n b.val (.pending r v rows::ms) tail
          return ⟨next.out,fun suf post => .tag vis.down nd.down root shape clean.down av.down fr.down
            ne.down b.property (next.plug suf post)⟩
        | _ => throw "unknown type"
      | _ =>
        match Γ.lookup r with
        | none => throw "shared tag without shared binding"
        | some key =>
          let m ← need ((r,key) ∈ Γ) "shared binding"
          let freshName ← fresh a v
          let clean ← clear Γ v
          let av ← avoid ms v
          let scalar ← need (a.scalar (.var r) = true) "not scalar"
          let next ← fragment abi ts Γ n {a with log := .lookAt v :: a.log} ms tail
          return ⟨next.out,fun suf post => .scalar vis.down m.down clean.down av.down freshName.down scalar.down (next.plug suf post)⟩
    | .ins (.set d (.load (.var r) off))::tail =>
      match (dependent := true) ms with
      | .active q v j row::rest =>
        if q ≠ r then
          unless rest.any (fun p => match p with | .active x .. => x == r | _ => false) do
            throw "load without matching row"
          let shifted ← fragment abi ts Γ n a (rest ++ [.active q v j row])
            (.ins (.set d (.load (.var r) off))::tail)
          return ⟨shifted.out,fun suf post => .reorder vis.down (by rw [← List.singleton_append]; exact List.perm_append_comm) (shifted.plug suf post)⟩
        let clean ← clear Γ d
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
          let learned := learn Γ rest q i d k
          let next ← fragment abi ts learned.val n b.val (.active q v j (row.set i none)::rest) tail
          return ⟨next.out,fun suf post => by
            have eq := same.down.2
            change off = 8*(i+1) at eq
            rw [← same.down.1,eq]
            exact .load vis.down av.down clean.down field.down kind decl.down fr.down
              ne.down b.property learned.property (next.plug suf post)⟩
      | _ => throw "load without active row"
    | .ins (.call ds id args)::tail =>
      match decl : ts.fns[id]?.join with
      | none => throw "ordinary callee"
      | some sig =>
        let clean ← clearAll Γ ds
        let target ← need ((id,sig.args.map Multi.erased,sig.result.map Multi.erased) ∈ abi.direct) "target"
        let t ← checked (move ts.defs a sig.args args)
        let b ← checked (scan ts a (.call ds id args))
        let dest ← need (Multi.attach ds sig.result t.val.roots = some b.val.roots) "destinations"
        let next ← fragment abi ts Γ n b.val [] tail
        return ⟨next.out,fun suf post => .direct vis.down nd.down decl target.down t.property clean.down dest.down b.property (next.plug suf post)⟩
    | .ins (.set d (.bin op x y))::tail =>
      let clean ← clear Γ d
      let ok ← need (a.scalar x = true ∧ a.scalar y = true) "non-scalar bin"
      let av ← avoid ms d
      let fr ← fresh a d
      let next ← fragment abi ts Γ n a ms tail
      return ⟨next.out,fun suf post => .bin vis.down clean.down av.down fr.down
        (by simp [scan,ok.down.1,ok.down.2]; rfl) (next.plug suf post)⟩
    | .ins (.callPtr ..)::_ => throw "indirect"
    | .last (.again _)::_ => throw "again"
    | .last (.call ..)::_ => throw "tail call"
    | _ => throw "other instruction"

-- A join holds a bounded set of distinct labels. In particular, two
-- identical scalar arms do not double the work in the next switch.
abbrev Labels := List (Option ExitState)

def All (abi : Targets) (ts : Types) (ss : Labels) (l : List Task) :=
  ∀ q ∈ ss, After abi ts l q

structure Batch (abi : Targets) (ts : Types) (P : List Task → Prop) where
  out : Labels
  plug : ∀ suffix, All abi ts out suffix → P suffix

def gather {abi ts} {α : Type} (xs : List α) (P : Nat → α → List Task → Prop)
    (f : ∀ j x, Except String (Batch abi ts (P j x))) :
    Except String (Batch abi ts (fun l => ∀ j x, xs[j]? = some x → P j x l)) :=
  match xs with
  | [] => pure ⟨[],by simp⟩
  | x::xs => do
    let head ← f 0 x
    let tail ← gather xs (fun j => P (j+1)) (fun j y => f (j+1) y)
    let merged := (head.out ++ tail.out).eraseDups
    if merged.length > 8 then throw "different ownership at join"
    return ⟨merged,by
      intro l post j y e
      cases j with
      | zero =>
        cases e
        exact head.plug l fun q m => post q (List.mem_eraseDups.mpr (List.mem_append_left _ m))
      | succ j =>
        exact tail.plug l (fun q m => post q (List.mem_eraseDups.mpr (List.mem_append_right _ m))) j y e⟩

def startArm (ts : Types) (w : Operand) (count j : Nat) : Option ExitState → Option ExitState
  | none => none
  | some (Γ,a,ms) =>
    let b := (Pool.arm ts a w count j).toOption.getD {}
    let phases := if (checkPlain ms w).isOk then ms else match ms with
      | .pending r v rows::rest => .active r v j (rows[j]?.getD [])::rest
      | _ => ms
    some (Γ,b,phases)

def ReadySwitch (abi : Targets) (ts : Types) (w : Operand) (count : Nat) (q : Option ExitState) :=
  (∀ (cs : List (List Ins × List Operand)) ds l, cs.length = count →
    (∀ j b, cs[j]? = some b → After abi ts (b.1.map Task.ins ++ .join ds b.2 :: l)
      (startArm ts w count j q)) → After abi ts (.ins (.switch w cs ds)::l) q) ∧
  (∀ (cs : List (List Ins × Last)), cs.length = count →
    (∀ j b, cs[j]? = some b → After abi ts (tasks b) (startArm ts w count j q)) →
    After abi ts [.last (.switch w cs)] q)

def prepare (abi : Targets) (ts : Types) (sel : Operand) (count : Nat) (q : Option ExitState) :
    Except String (Evidence (ReadySwitch abi ts sel count q)) := do
  match (dependent := true) q with
  | none => throw "switch after terminator"
  | some (Γ,a,ms) =>
    let vis ← visible ts.info ms a.fields
    if h : (checkPlain ms sel).isOk = true then
      let plain := of_check _ h
      return ⟨by
        constructor
        · intro cs ds l size arms
          refine .split vis.down plain ?_
          intro j c ys b hit e
          subst count
          simpa [startArm,Except.toOption,h,e,After] using arms j (c,ys) hit
        · intro cs size arms
          refine .cases vis.down plain ?_
          intro j block b hit e
          subst count
          simpa [startArm,Except.toOption,h,e,After] using arms j block hit⟩
    match (dependent := true) sel, ms with
    | .var v, .pending r u rows::rest =>
      let same ← need (u = v) "different pending tag"
      let av ← avoid rest u
      let size ← need (count = rows.length) "arm count"
      return ⟨by
        obtain rfl := same.down
        have no : (checkPlain (.pending r u rows::rest) (.var u)).isOk ≠ true := by
          intro ok
          have plain : Avoid (.pending r u rows::rest) u := of_check _ ok
          exact (plain _ (List.mem_cons_self ..)).2 rfl
        constructor
        · intro cs ds l len arms
          refine .choose vis.down av.down (len.trans size.down) ?_
          intro j row c ys b hit pick e
          subst count
          simpa [startArm,Except.toOption,no,e,hit,After] using arms j (c,ys) pick
        · intro cs len arms
          refine .branch vis.down av.down (len.trans size.down) ?_
          intro j row block b hit pick e
          subst count
          simpa [startArm,Except.toOption,no,e,hit,After] using arms j block pick⟩
    | _,_ => throw "selector overlaps a saved local"

def finishBatch {abi ts P} (b : Batch abi ts P) : Except String (Evidence (P [])) := do
  let ok ← need (b.out.all Option.isNone = true) "missing terminator"
  return ⟨b.plug [] (by
    intro q m
    rw [Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok.down q m)]
    rfl)⟩

def sweep (abi : Targets) (ts : Types) (fuel : Nat) (ss : Labels) (l : List Task) :
    Except String (Batch abi ts (fun suffix => All abi ts ss (l ++ suffix))) :=
  match fuel with
  | 0 => throw "instruction budget"
  | n+1 => do
    match (dependent := true) l with
    | [] => return ⟨ss,fun _ h => h⟩
    | .ins (.switch w cs ds)::tail =>
      let ok ← allAt ss (fun _ => ReadySwitch abi ts w cs.length)
        (fun _ q _ => prepare abi ts w cs.length q)
      let arms ← gather (abi := abi) (ts := ts) cs (fun j b suffix =>
        All abi ts (ss.map (startArm ts w cs.length j))
          ((b.1.map Task.ins ++ [.join ds b.2]) ++ suffix)) fun j b =>
            sweep abi ts n (ss.map (startArm ts w cs.length j)) (b.1.map Task.ins ++ [.join ds b.2])
      let next ← sweep abi ts n arms.out tail
      return ⟨next.out,by
        intro suffix post q mem
        obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
        refine (ok.down i q h).1 cs ds (tail ++ suffix) rfl ?_
        intro j b pick
        simpa using arms.plug _ (next.plug suffix post) j b pick _ (List.mem_map_of_mem mem)⟩
    | [.last (.switch w cs)] =>
      let ok ← allAt ss (fun _ => ReadySwitch abi ts w cs.length)
        (fun _ q _ => prepare abi ts w cs.length q)
      let arms ← allAt cs (fun j b => All abi ts (ss.map (startArm ts w cs.length j)) (tasks b))
        fun j b _ => do
          let e ← finishBatch (← sweep abi ts n (ss.map (startArm ts w cs.length j)) (tasks b))
          return ⟨by simpa using e.down⟩
      return ⟨[none],by
        intro suffix post q mem
        have empty : suffix = [] := post none (by simp)
        subst suffix
        obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
        exact (ok.down i q h).2 cs rfl fun j b e =>
          arms.down j b e _ (List.mem_map_of_mem mem)⟩
    | t::tail =>
      let step ← gather (abi := abi) (ts := ts) ss (fun _ q suffix => After abi ts (t::suffix) q)
        fun _ q => do
          match (dependent := true) q with
          | none => throw "instruction after terminator"
          | some (Γ,a,ms) =>
            let p ← fragment abi ts Γ (ms.length+2) a ms [t]
            return ⟨[p.out],fun suffix post => p.plug suffix (post _ (by simp))⟩
      let next ← sweep abi ts n step.out tail
      return ⟨next.out,by
        intro suffix post q mem
        obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
        exact step.plug _ (next.plug suffix post) i q h⟩

def synth (abi : Targets) (ts : Types) (Γ : Multi.Env) (fuel : Nat)
    (a : Facts) (ms : List Phase) (l : List Task) :
    Except String (Evidence (Multi.Program abi ts Γ a ms l)) := do
  let ok ← finishBatch (← sweep abi ts fuel [some (Γ,a,ms)] l)
  return ⟨by simpa [After] using ok.down (some (Γ,a,ms)) (by simp)⟩

def targets (ts : Types) : Targets := {
  unpack := ts.captures.toList.zipIdx.filterMap fun (entry,i) =>
    entry.map fun row => (word i,row.length)
  direct := ts.fns.toList.zipIdx.filterMap fun (entry,i) =>
    entry.map fun sig => (i,sig.args.map Multi.erased,sig.result.map Multi.erased) }

def inputs (ts : Types) : Multi.Env :=
  ts.info.sig.args.zipIdx.filterMap fun (k,i) => match k with
    | .data key false => some (i,key)
    | _ => none

end Coverage
