import Yuta.Surface.WasmMemory.Unbox
import Yuta.Surface.WasmMemory.Projecting

namespace Surface.Wasm.Memory.Path.LinearIR.Rows
open Pool

inductive Phase where
  | free
  | pending (r v : Nat) (rows : List Row)
  | active (r v j : Nat) (row : Row)

def Visible (info : IR.Info) (a : Facts) : Phase → Prop
  | .active r v j row =>
    ∀ d q off k, a.fields.lookup d = some (q,off,k) →
      ∃ i, q = r ∧ off = 8*(i+1) ∧ (d,i+1) ∈ slots info v j ∧ i < row.length
  | _ => a.fields = []

def Resource (ts : Types) (a : Facts) (u : View) (ns : Bank) : Phase → Prop
  | .free => Forest ts.defs u a ns
  | .pending r v rows => Pending ts.defs u ns a.roots r v rows
  | .active r v j row => Payload ts.defs u ns a.roots r v j row (some (slots ts.info v j))

-- All side conditions on this syntax tree concern only the checker,
-- declarations and operands. Even the selected row of an unknown
-- constructor is quantified over all statically possible arms.
inductive Program (ts : Types) (plan : PoolPlan) : Facts → Phase → List Task → Prop where
  | make {a b m j d args key tail}
      (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup)
      (tag : j < modulus) (size : args.length+1 < limit)
      (ok : scan ts a (.set d (.make (.const j :: args) key)) = .ok b)
      (next : Program ts plan b .free tail) :
      Program ts plan a m (.ins (.set d (.make (.const j :: args) key))::tail)
  | tag {a b r v key rows tail} (visible : Visible ts.info a .free)
      (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.cell key))
      (shape : ts.defs.lookup key = some rows) (hit : widths plan v r = rowWidths rows)
      (fresh : FreshName a.roots v) (ne : r ≠ v)
      (ok : scan ts a (.set v (.tag (.var r))) = .ok b)
      (next : Program ts plan b (.pending r v rows) tail) :
      Program ts plan a .free (.ins (.set v (.tag (.var r)))::tail)
  | choose {a r v rows cs ds tail} (visible : Visible ts.info a (.pending r v rows))
      (size : cs.length = rows.length)
      (arms : ∀ j row code ys b, rows[j]? = some row → cs[j]? = some (code,ys) →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program ts plan b (.active r v j row) (code.map Task.ins ++ .join ds ys :: tail)) :
      Program ts plan a (.pending r v rows) (.ins (.switch (.var v) cs ds)::tail)
  | branch {a r v rows cs} (visible : Visible ts.info a (.pending r v rows))
      (size : cs.length = rows.length)
      (arms : ∀ j row block b, rows[j]? = some row → cs[j]? = some block →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program ts plan b (.active r v j row) (tasks block)) :
      Program ts plan a (.pending r v rows) [.last (.switch (.var v) cs)]
  | load {a b r v j row i k d tail} (visible : Visible ts.info a (.active r v j row))
      (field : a.fields.lookup d = some (r,8*(i+1),k)) (kind : row[i]? = some k)
      (decl : (d,i+1) ∈ slots ts.info v j) (fresh : FreshName a.roots d) (ne : r ≠ d)
      (ok : scan ts a (.set d (.load (.var r) (8*(i+1)))) = .ok b)
      (next : Program ts plan b (.active r v j (row.set i none)) tail) :
      Program ts plan a (.active r v j row) (.ins (.set d (.load (.var r) (8*(i+1))))::tail)
  | join {a b ds args tail m} (visible : Visible ts.info a m)
      (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst) (apart : ∀ d ∈ ds, Operand.var d ∉ args)
      (nd : (a.roots.map Prod.fst).Nodup) (ok : rename ts a ds args = .ok b)
      (next : Program ts plan b .free tail) : Program ts plan a m (.join ds args::tail)
  | done {a m ys} (visible : Visible ts.info a m) : Program ts plan a m [.last (.give ys)]

def mark (ts : Types) (plan : PoolPlan) : Label := fun a l u ns =>
  BoundedConstants ts.defs u.start ∧ (∀ r, u.val r < modulus) ∧
  ∃ m, Program ts plan a m l ∧ Resource ts a u ns m

variable {ts : Types} {a b : Facts} {u : View} {ns : Bank} {m : Phase}
    {plan : PoolPlan} {l : List Task} {api : Interface}

theorem Program.visible (code : Program ts plan a m l) : Visible ts.info a m := by
  cases code <;> assumption

theorem Resource.forest (h : Resource ts a u ns m) : Forest ts.defs u a ns := by
  cases m with
  | free => exact h
  | pending =>
    obtain ⟨_,_,_,_,stock,_⟩ := h
    exact stock.forest a rfl
  | active =>
    obtain ⟨_,_,stock,_⟩ := h
    exact stock.forest a rfl

theorem shape (h : mark ts plan a l u ns) : Shape ts api a l u ns := by
  obtain ⟨_,_,m,code,res⟩ := h
  refine ⟨res.forest,?_,?_⟩
  · have vis := code.visible
    intro d r off k h
    cases m with
    | free | pending => simp [show a.fields = [] from vis] at h
    | active =>
      obtain ⟨i,rfl,rfl,decl,lt⟩ := vis d r off k h
      obtain ⟨_,ws,_,cs,loans⟩ := res
      have valid : i < ws.length := by rwa [cs.length]
      exact (loans _ _ (List.getElem?_eq_getElem valid)).field decl
  · cases code with
    | make _ _ _ size => exact ⟨by simp,size⟩
    | tag _ _ root => intro scalar; simp [Facts.scalar,root] at scalar
    | choose | branch | load | join | done => trivial

end Surface.Wasm.Memory.Path.LinearIR.Rows
