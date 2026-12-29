import Yuta.Surface.WasmMemory.Children
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

-- A row may have any number of fields. The residual row records which
-- children have not yet been transferred to locals.
def Slot (u : View) (ns : Bank) (r v j i : Nat) (w : Word) (fs : Option (List (Nat × Nat))) :=
  (∃ x ∈ ns, Ref u r x ∧ x.ptr < u.entry ∧ x.data[i+1]? = some w) ∨
  (∃ z ∈ u.permissions, z.root = r ∧ u.val r = z.ptr ∧ u.gen r = z.gen ∧
    z.tag = v ∧ z.arm = j ∧ z.fields = fs ∧ i+1 < u.width z.ptr ∧ z.saved (i+1) = w)

def layout (defs : Shapes) : Layout := ⟨defs,fun _ _ _ => none⟩

def Payload (defs : Shapes) (u : View) (ns : Bank) (rs : List (Nat × Root))
    (r v j : Nat) (row : Row) (fs : Option (List (Nat × Nat))) (ss extra : Bank := []) :=
  ∃ xs ws, Stock (layout defs) u ns ss rs (xs ++ extra) ∧ Children defs u.start row ws xs ∧
    ∀ i w, ws[i]? = some w → Slot u ns r v j i w fs

variable {s t : State} {ns : Bank} {defs : Shapes} {rs : List (Nat × Root)}
    {r v j i d : Nat} {w : Word} {info : IR.Info} {row : Row} {u : View}

theorem Slot.field (slot : Slot u ns r v j i w (some (slots info v j)))
    (decl : (d,i+1) ∈ slots info v j) : Field info u ns d r (8*(i+1)) := by
  refine ⟨i+1,rfl,by omega,?_⟩
  rcases slot with ⟨x,m,ref,old,data⟩ | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,_⟩
  · exact .inl ⟨x,m,ref,old,(List.getElem?_eq_some_iff.mp data).choose⟩
  · exact .inr ⟨z,m,root,ptr,gen,by rwa [tag,arm],by rwa [tag,arm],lt⟩

theorem Slot.read (slot : Slot (view s) ns r v j i w (some (slots info v j)))
    (decl : (d,i+1) ∈ slots info v j) (g : Good s.heap)
    (ready : Ready info s) (back : Backed s.heap ns) :
    Path.read s d r (i+1) = .ok s.heap w.val := by
  rcases slot with ⟨x,m,ref,old,data⟩ | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,val⟩
  · have b := back.valid _ m
    have rd := live_read g b ref (i := i+1) (List.getElem?_eq_some_iff.mp data).choose
    rw [← (show x.ptr = s.val r from ref.1),b.words _ _ data] at rd
    simp only [Path.read,show s.val r = x.ptr from ref.1.symm,rd]
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    have t : x.tag = v := tag
    have a : x.arm = j := arm
    rw [read_active (r := r) g ready h ptr gen root (by rwa [t,a]) (by rwa [t,a]) lt]
    exact congrArg (fun y : Word => Result.ok s.heap y.val) val

theorem Payload.activate {ss extra : Bank} (h : Payload defs (view s) ns rs r v j row none ss extra) (info : IR.Info) :
    Payload defs (view (Path.arm info s (.var v) j)) ns rs r v j row (some (slots info v j)) ss extra := by
  obtain ⟨xs,ws,b,ch,loan⟩ := h
  refine ⟨xs,ws,b.keep rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩),ch,?_⟩
  intro i w mem
  rcases loan i w mem with old | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,val⟩
  · exact .inl old
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  have t : x.tag = v := tag
  have a : x.arm = j := arm
  have f : x.fields = none := fs
  have eq : Path.activate info v j x = {x with fields := some (slots info v j)} := by
    simp [Path.activate,t,a,f]
  refine .inr ⟨permit {x with fields := some (slots info v j)},?_,root,ptr,gen,tag,arm,rfl,lt,val⟩
  exact List.mem_map_of_mem (eq ▸ (show Path.activate info v j x ∈ s.tickets.map
    (Path.activate info v j) from List.mem_map_of_mem h))

def addField (rs : List (Nat × Root)) (d : Nat) : Option String → List (Nat × Root)
  | none => rs
  | some key => (d,.cell key)::rs

theorem Payload.load {ss extra : Bank} {k : Option String} {c : Context}
    (h : Payload defs (view s) ns rs r v j row (some (slots info v j)) ss extra)
    (kind : row[i]? = some k) (decl : (d,i+1) ∈ slots info v j)
    (fresh : FreshName rs d) (ne : r ≠ d)
    (g : Good s.heap) (ready : Ready info s) (back : Backed s.heap ns)
    (ok : setExp c s d (.load (.var r) (8*(i+1))) = .ok t) :
    Payload defs (view t) ns (addField rs d k) r v j (row.set i none) (some (slots info v j)) ss extra ∧
    ∀ q, t.val q < modulus ∨ t.val q = s.val q := by
  obtain ⟨xs,ws,b,ch,loan⟩ := h
  have lt : i < ws.length := by rw [ch.length]; exact (List.getElem?_eq_some_iff.mp kind).choose
  have rd := (loan i _ (List.getElem?_eq_getElem lt)).read decl g ready back
  simp [setExp,rd,next] at ok
  subst t
  constructor
  · have keep : ∀ a y, ws[a]? = some y →
        Slot (view (Path.bind s d ws[i].val (s.heap.epoch ws[i].val))) ns r v j a y
          (some (slots info v j)) := by
      intro a y m; simpa [Slot,Ref,view,Path.bind,put_ne ne] using loan a y m
    cases k with
    | none =>
      have same : ∀ (row : Row) i, row[i]? = some none → row.set i none = row := by
        intro row
        induction row with
        | nil => intros; contradiction
        | cons k row ih =>
          intro a m
          cases a with
          | zero => simp at m; simp [m]
          | succ a => simp [ih a m]
      rw [same row i kind]
      exact ⟨_,_,b.keep rfl rfl (fun q k m => ⟨put_ne (fresh q k m) _ _,put_ne (fresh q k m) _ _⟩),ch,keep⟩
    | some key =>
      obtain ⟨left,res,stock⟩ := extract_local b ch back kind (List.getElem?_eq_getElem lt) fresh
      exact ⟨left,ws,stock,res,keep⟩
  · intro q
    by_cases e : q = d
    · subst q; exact .inl (by simp [Path.bind,put_at])
    · exact .inr (put_ne e _ _)

end Surface.Wasm.Memory.Path.LinearIR
