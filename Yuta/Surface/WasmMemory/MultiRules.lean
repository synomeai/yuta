import Yuta.Surface.WasmMemory.Arguments
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {abi : Targets} {l : List Task}

def Plain (ms : List Phase) : Operand → Prop
  | .const _ => True
  | .var v => Avoid ms v

-- Simultaneous renaming transfers the evidence for a closure header.
def renameTargets : List Phase → List Nat → List Operand → List Phase
  | .target r table n :: ms, [d], [.var q] =>
    .target (if r = q then d else r) table n :: ms
  | ms, _, _ => ms

inductive Notes (Γ : Env) (r : Nat) (args : List Operand) : List Phase → Prop where
  | nil : Notes Γ r args []
  | cons {src key i rest} (mem : (src,key) ∈ Γ) (get : args[i]? = some (.var src))
      (tail : Notes Γ r args rest) : Notes Γ r args (.memo r i src::rest)

inductive Learn (Γ : Env) (ms : List Phase) (r i d : Nat) : Option String → Env → Prop where
  | skip {k} : Learn Γ ms r i d k Γ
  | shared {src key} (mem : (src,key) ∈ Γ) (hit : Phase.memo r i src ∈ ms) :
      Learn Γ ms r i d none ((d,key)::Γ)

inductive Program (abi : Targets) (ts : Types) : Env → Facts → List Phase → List Task → Prop where
  | make {Γ a b m j d args key tail notes}
      (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup)
      (clear : Clear Γ d) (tag : j < modulus) (size : args.length+1 < limit)
      (ok : scan ts a (.set d (.make (.const j :: args) key)) = .ok b)
      (track : Notes Γ d args notes)
      (next : Program abi ts Γ b notes tail) :
      Program abi ts Γ a m (.ins (.set d (.make (.const j :: args) key))::tail)
  | tag {Γ a b r v key rows tail ms} (visible : Visible ts.info a ms)
      (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.cell key))
      (shape : ts.defs.lookup key = some rows)
      (clear : Clear Γ v) (avoid : Avoid ms v) (fresh : FreshName a.roots v) (ne : r ≠ v)
      (ok : scan ts a (.set v (.tag (.var r))) = .ok b)
      (next : Program abi ts Γ b (.pending r v rows :: ms) tail) :
      Program abi ts Γ a ms (.ins (.set v (.tag (.var r)))::tail)
  | choose {Γ a ms r v rows cs ds tail} (visible : Visible ts.info a (.pending r v rows :: ms))
      (avoid : Avoid ms v) (size : cs.length = rows.length)
      (arms : ∀ j row code ys b, rows[j]? = some row → cs[j]? = some (code,ys) →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program abi ts Γ b (.active r v j row :: ms) (code.map Task.ins ++ .join ds ys :: tail)) :
      Program abi ts Γ a (.pending r v rows :: ms) (.ins (.switch (.var v) cs ds)::tail)
  | branch {Γ a ms r v rows cs} (visible : Visible ts.info a (.pending r v rows :: ms))
      (avoid : Avoid ms v) (size : cs.length = rows.length)
      (arms : ∀ j row block b, rows[j]? = some row → cs[j]? = some block →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program abi ts Γ b (.active r v j row :: ms) (tasks block)) :
      Program abi ts Γ a (.pending r v rows :: ms) [.last (.switch (.var v) cs)]
  | load {Γ a ms b r v j row i k d tail Δ} (visible : Visible ts.info a (.active r v j row :: ms))
      (avoid : Avoid ms d) (clear : Clear Γ d)
      (field : a.fields.lookup d = some (r,8*(i+1),k)) (kind : row[i]? = some k)
      (decl : (d,i+1) ∈ slots ts.info v j) (fresh : FreshName a.roots d) (ne : r ≠ d)
      (ok : scan ts a (.set d (.load (.var r) (8*(i+1)))) = .ok b)
      (learn : Learn Γ ms r i d k Δ)
      (next : Program abi ts Δ b (.active r v j (row.set i none) :: ms) tail) :
      Program abi ts Γ a (.active r v j row :: ms) (.ins (.set d (.load (.var r) (8*(i+1))))::tail)
  | join {Γ a b ds args tail m} (visible : Visible ts.info a m)
      (avoid : ∀ d ∈ ds, Avoid m d) (clear : ∀ d ∈ ds, Clear Γ d) (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst) (apart : ∀ d ∈ ds, Operand.var d ∉ args)
      (nd : (a.roots.map Prod.fst).Nodup) (ok : rename ts a ds args = .ok b)
      (next : Program abi ts Γ b (renameTargets m ds args) tail) : Program abi ts Γ a m (.join ds args::tail)
  | split {Γ a ms w cs ds tail} (visible : Visible ts.info a ms) (plain : Plain ms w)
      (arms : ∀ j code ys b, cs[j]? = some (code,ys) → Pool.arm ts a w cs.length j = .ok b →
        Program abi ts Γ b ms (code.map Task.ins ++ .join ds ys :: tail)) :
      Program abi ts Γ a ms (.ins (.switch w cs ds)::tail)
  | cases {Γ a ms w cs} (visible : Visible ts.info a ms) (plain : Plain ms w)
      (arms : ∀ j block b, cs[j]? = some block → Pool.arm ts a w cs.length j = .ok b →
        Program abi ts Γ b ms (tasks block)) :
      Program abi ts Γ a ms [.last (.switch w cs)]
  | done {Γ a m ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.give ys)]
  | again {Γ a m ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.again ys)]
  | tail {Γ a m id ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.call id ys)]

  | reorder {Γ a m ms l} (visible : Visible ts.info a m) (p : m.Perm ms)
      (next : Program abi ts Γ a ms l) : Program abi ts Γ a m l
  | scalar {Γ a m r v k tail} (visible : Visible ts.info a m)
      (shared : (r,k) ∈ Γ) (clear : Clear Γ v) (avoid : Avoid m v)
      (fresh : FreshName a.roots v) (scalar : a.scalar (.var r) = true)
      (next : Program abi ts Γ {a with log := .lookAt v :: a.log} m tail) :
      Program abi ts Γ a m (.ins (.set v (.tag (.var r)))::tail)
  | bin {Γ a m d op x y tail} (visible : Visible ts.info a m)
      (clear : Clear Γ d) (avoid : Avoid m d) (fresh : FreshName a.roots d)
      (ok : scan ts a (.set d (.bin op x y)) = .ok a)
      (next : Program abi ts Γ a m tail) :
      Program abi ts Γ a m (.ins (.set d (.bin op x y))::tail)
  | copy {Γ a b m d r k tail} (visible : Visible ts.info a m)
      (shared : (r,k) ∈ Γ) (clear : Clear Γ d) (avoid : Avoid m d)
      (fresh : FreshName a.roots d) (ok : rename ts a [d] [.var r] = .ok b)
      (roots : b.roots = a.roots)
      (next : Program abi ts ((d,k)::Γ) b m tail) :
      Program abi ts Γ a m (.join [d] [.var r]::tail)

  | closure {Γ a b ms j d args tail}
      (visible : Visible ts.info a ms) (nd : (a.roots.map Prod.fst).Nodup)
      (clear : Clear Γ d) (tag : j < modulus) (size : args.length+1 < limit)
      (ok : scan ts a (.set d (.make (.const j :: args) none)) = .ok b)
      (decl : (word j,args.length) ∈ abi.unpack)
      (next : Program abi ts Γ b [.target d abi.unpack args.length] tail) :
      Program abi ts Γ a ms (.ins (.set d (.make (.const j :: args) none))::tail)
  | ptr {Γ a b r ms ds d op} {row : Row} {tail}
      (visible : Visible ts.info a (.target r abi.unpack row.length::ms))
      (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.closure row))
      (clear : ∀ q ∈ d::ds, Clear Γ q)
      (dest : attach (d::ds) row (a.roots.filter (·.1 != r)) = some b.roots)
      (ok : scan ts a (.callPtr (d::ds) (.var r) [op]) = .ok b)
      (next : Program abi ts Γ b [] tail) :
      Program abi ts Γ a (.target r abi.unpack row.length::ms) (.ins (.callPtr (d::ds) (.var r) [op])::tail)
  | direct {Γ a b t ms ds id args} {input output : Row} {tail}
      (visible : Visible ts.info a ms)
      (nd : (a.roots.map Prod.fst).Nodup)
      (sig : ts.fns[id]?.join = some ⟨input,output⟩)
      (target : (id,input.map erased,output.map erased) ∈ abi.direct)
      (moved : move ts.defs a input args = .ok t)
      (clear : ∀ q ∈ ds, Clear Γ q)
      (dest : attach ds output t.roots = some b.roots)
      (ok : scan ts a (.call ds id args) = .ok b)
      (next : Program abi ts Γ b [] tail) :
      Program abi ts Γ a ms (.ins (.call ds id args)::tail)

def mark (abi : Targets) (D : Layout) (ts : Types) : Label := fun a l u ns =>
  BoundedConstants ts.defs u.start ∧ (∀ r, u.val r < modulus) ∧
  ∃ Γ ms, Program abi ts Γ a ms l ∧ Resource D ts a u ns Γ ms

theorem Program.visible (code : Program abi ts Γ a ms l) : Visible ts.info a ms := by
  cases code <;> assumption

theorem Program.needs {invoke : Invoke} (calls : Calls (layout ts.defs) abi api invoke)
    (constants : BoundedConstants ts.defs u.start) (words : ∀ r, u.val r < modulus)
    (code : Program abi ts Γ a ms l) (res : Resource D ts a u ns Γ ms) :
    Needs api u ns a l := by
  induction code with
  | direct _ nd _ target moved =>
    obtain ⟨_,roots,sub,lin⟩ := res.forest
    obtain ⟨xs,_,input,_,p⟩ := move_args constants words moved nd roots sub
    intro h start entry good back reg
    exact (calls.direct _ _ _ target).domain (spent := xs) good back reg
      (by rw [start]; exact constants) (by rw [start]; exact input)
      (by rw [entry]; exact (List.pairwise_append.mp (linear_perm p lin)).1)
  | @ptr _ _ _ r j _ _ op _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_,_,_,saved,_⟩ := res
    cases saved with
    | target known =>
      intro x m ref i data h
      obtain ⟨_,ws,eq,len,target⟩ := known x m ref
      rw [eq] at h; cases h
      have yes := (calls.unpacked _ _ target).domain ns x _ (arg u op) m eq len
      simpa only [ptrReq,List.map_cons,List.map_nil,arg,Cell.ref,ref.1,ref.2] using yes
  | make _ _ _ _ size | closure _ _ _ _ size => exact ⟨by simp,size⟩
  | tag _ _ root => intro scalar; simp [Facts.scalar,root] at scalar
  | scalar _ shared => exact fun _ => res.scalar shared
  | reorder _ p _ ih => exact ih (res.permute p)
  | choose | branch | load | join | done | again | tail | split | cases | bin | copy => trivial

theorem shape {invoke : Invoke} (calls : Calls (layout ts.defs) abi api invoke) (h : mark abi D ts a l u ns) : Shape ts api a l u ns := by
  obtain ⟨constants,words,_,_,code,res⟩ := h
  refine ⟨res.forest,?_,code.needs calls constants words res⟩
  intro d r off k h
  obtain ⟨v,j,row,i,m,rfl,decl,lt⟩ := code.visible d r off k h
  obtain ⟨_,_,_,saved,_⟩ := res
  exact saved.field m lt decl

theorem op_bound {x y n : Nat} {op : Op} (hx : x < modulus)
    (e : op.run x y = some n) : n < modulus := by
  have p : 0 < wordSize := by decide
  cases op <;> simp only [Op.run] at e <;> (try split at e) <;> cases e
  all_goals first
    | exact Nat.mod_lt _ p
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
    | exact Nat.lt_of_le_of_lt Nat.and_le_left hx
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    | assumption | decide

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
