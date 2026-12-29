import Yuta.Surface.WasmMemory.Suspended
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

abbrev Env := List (Nat × String)

def Locals (D : Layout) (u : View) (ss : Bank) (Γ : Env) :=
  ∀ r key, (r,key) ∈ Γ → Shared D u.start ss key (u.val r) ∧
    ∀ x ∈ ss, x.ptr = u.val r → x.gen = u.gen r

def Clear (Γ : Env) (d : Nat) := ∀ r key, (r,key) ∈ Γ → r ≠ d

def Resource (D : Layout) (ts : Types) (a : Facts) (u : View) (ns : Bank)
    (Γ : Env) (ms : List Phase) :=
  ∃ ss xs, Locals D u ss Γ ∧ Saved ts u ns ms xs ∧ Stock (layout ts.defs) u ns ss a.roots xs

def Visible (info : IR.Info) (a : Facts) (ms : List Phase) :=
  ∀ d r off k, a.fields.lookup d = some (r,off,k) →
    ∃ v j row i, Phase.active r v j row ∈ ms ∧ off = 8*(i+1) ∧
      (d,i+1) ∈ slots info v j ∧ i < row.length

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {plan : PoolPlan} {l : List Task}

theorem Locals.keep (h : Locals D u ss Γ) (st : z.start = u.start)
    (eq : ∀ r key, (r,key) ∈ Γ → z.val r = u.val r ∧ z.gen r = u.gen r) :
    Locals D z ss Γ := by
  intro r k m
  rw [st,(eq r k m).1,(eq r k m).2]
  exact h r k m

theorem Locals.shift (h : Locals D u ss Γ) (e : Shift u z ns bs d) (f : Clear Γ d) :
    Locals D z ss Γ := h.keep e.start fun r k m => ⟨e.val _ (f r k m),e.gen _ (f r k m)⟩

theorem Resource.forest (res : Resource D ts a u ns Γ ms) : Forest ts.defs u a ns := by
  obtain ⟨_,_,_,_,stock⟩ := res
  exact stock.forest a rfl

theorem Resource.scalar {key : String} (res : Resource D ts a u ns Γ ms)
    (m : (r,key) ∈ Γ) : ScalarBox u ns r := by
  obtain ⟨_,_,locals,_,stock⟩ := res
  obtain ⟨graph,gen⟩ := locals r key m
  generalize e : u.val r = p at graph
  cases graph with
  | imm small => exact .inl (by rwa [e])
  | node mem => exact .inr ⟨_,stock.shared mem,⟨e.symm,gen _ mem e.symm⟩,stock.publicCells _ mem⟩

theorem Saved.field {j i : Nat} {row : Row} (saved : Saved ts u ns ms xs)
    (m : Phase.active r v j row ∈ ms) (lt : i < row.length)
    (decl : (d,i+1) ∈ slots ts.info v j) : Field ts.info u ns d r (8*(i+1)) := by
  induction saved with
  | nil => contradiction
  | memo _ _ ih | target _ _ ih => exact ih (by simpa using m)
  | pending _ _ _ _ ih => exact ih (by simpa using m)
  | @active _ _ _ _ ws _ _ _ ch loan _ ih =>
    rcases List.mem_cons.mp m with e|mem
    · cases e
      have valid : i < ws.length := by rwa [ch.length]
      exact (loan _ _ (List.getElem?_eq_getElem valid)).field decl
    · exact ih mem

theorem Saved.permute {ls : List Phase} (p : ms.Perm ls) (h : Saved ts u ns ms xs) :
    ∃ zs, Saved ts u ns ls zs ∧ zs.Perm xs := by
  induction p generalizing xs with
  | nil => exact ⟨_,h,.refl _⟩
  | cons _ _ ih =>
    cases h with
    | memo known rest =>
      obtain ⟨_,b,q⟩ := ih rest
      exact ⟨_,.memo known b,q⟩
    | target known rest =>
      obtain ⟨_,b,q⟩ := ih rest
      exact ⟨_,.target known b,q⟩
    | pending hit ch lo rest =>
      obtain ⟨_,b,q⟩ := ih rest
      exact ⟨_,.pending hit ch lo b,q.append_left _⟩
    | active ch lo rest =>
      obtain ⟨_,b,q⟩ := ih rest
      exact ⟨_,.active ch lo b,q.append_left _⟩
  | swap =>
    have swap : ∀ a b c : Bank, (b ++ (a ++ c)).Perm (a ++ (b ++ c)) := by
      intro a b c; rw [← List.append_assoc,← List.append_assoc]; exact List.perm_append_comm.append_right _
    cases h with
    | memo h1 t1 =>
      cases t1 with
      | memo h2 t2 => exact ⟨_,.memo h2 (.memo h1 t2),.refl _⟩
      | target h2 t2 => exact ⟨_,.target h2 (.memo h1 t2),.refl _⟩
      | pending h2 c2 l2 t2 => exact ⟨_,.pending h2 c2 l2 (.memo h1 t2),.refl _⟩
      | active c2 l2 t2 => exact ⟨_,.active c2 l2 (.memo h1 t2),.refl _⟩
    | target h1 t1 =>
      cases t1 with
      | memo h2 t2 => exact ⟨_,.memo h2 (.target h1 t2),.refl _⟩
      | target h2 t2 => exact ⟨_,.target h2 (.target h1 t2),.refl _⟩
      | pending h2 c2 l2 t2 => exact ⟨_,.pending h2 c2 l2 (.target h1 t2),.refl _⟩
      | active c2 l2 t2 => exact ⟨_,.active c2 l2 (.target h1 t2),.refl _⟩
    | pending h1 c1 l1 t1 =>
      cases t1 with
      | memo h2 t2 => exact ⟨_,.memo h2 (.pending h1 c1 l1 t2),.refl _⟩
      | target h2 t2 => exact ⟨_,.target h2 (.pending h1 c1 l1 t2),.refl _⟩
      | pending h2 c2 l2 t2 => exact ⟨_,.pending h2 c2 l2 (.pending h1 c1 l1 t2),swap _ _ _⟩
      | active c2 l2 t2 => exact ⟨_,.active c2 l2 (.pending h1 c1 l1 t2),swap _ _ _⟩
    | active c1 l1 t1 =>
      cases t1 with
      | memo h2 t2 => exact ⟨_,.memo h2 (.active c1 l1 t2),.refl _⟩
      | target h2 t2 => exact ⟨_,.target h2 (.active c1 l1 t2),.refl _⟩
      | pending h2 c2 l2 t2 => exact ⟨_,.pending h2 c2 l2 (.active c1 l1 t2),swap _ _ _⟩
      | active c2 l2 t2 => exact ⟨_,.active c2 l2 (.active c1 l1 t2),swap _ _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨_,b,q⟩ := ih h
    obtain ⟨_,d,r⟩ := ih' b
    exact ⟨_,d,r.trans q⟩

theorem Resource.permute {ls : List Phase} (h : Resource D ts a u ns Γ ms) (p : ms.Perm ls) :
    Resource D ts a u ns Γ ls := by
  obtain ⟨ss,xs,locals,saved,stock⟩ := h
  obtain ⟨zs,new,q⟩ := saved.permute p
  obtain ⟨ys,roots,sub,lin⟩ := stock.rest
  exact ⟨ss,zs,locals,new,stock.shared,stock.publicCells,fun _ m => stock.present (q.mem_iff.mp m),
    ys,roots,sub,linear_perm (q.append_right _) lin⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
