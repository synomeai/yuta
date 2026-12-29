import Yuta.Surface.WasmMemory.Arguments
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {abi : Targets} {l : List Task}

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
