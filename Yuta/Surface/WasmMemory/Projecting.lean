import Yuta.Surface.WasmMemory.Opening
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
variable {x : Cell} {j w : Word} {info : IR.Info} {fs : Option (List (Nat × Nat))}

theorem Loan.activate (h : Loan (view s) ns r v j w none) (i : IR.Info) :
    Loan (view (Path.arm i s (.var v) j.val)) ns r v j w (some (slots i v j.val)) := by
  rcases h with old | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,val⟩
  · exact .inl old
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  have t : x.tag = v := tag
  have a : x.arm = j.val := arm
  have f : x.fields = none := fs
  have eq : Path.activate i v j.val x = {x with fields := some (slots i v j.val)} := by
    simp [Path.activate,t,a,f]
  refine .inr ⟨permit {x with fields := some (slots i v j.val)},?_,root,ptr,gen,tag,arm,rfl,lt,val⟩
  exact List.mem_map_of_mem (eq ▸ (show Path.activate i v j.val x ∈ s.tickets.map
    (Path.activate i v j.val) from List.mem_map_of_mem h))

theorem arm_step (h : Opened D (view s) ns rs r v j k none) (i : IR.Info) :
    Opened D (view (Path.arm i s (.var v) j.val)) ns rs r v j k (some (slots i v j.val)) := by
  obtain ⟨tag,ss,xs,w,b,obj,loan⟩ := h
  exact ⟨tag,ss,xs,w,b.keep rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩),obj,loan.activate i⟩

theorem Loan.field (h : Loan u ns r v j w (some (slots info v j.val)))
    (decl : (d,1) ∈ slots info v j.val) : Field info u ns d r 8 := by
  refine ⟨1,rfl,by decide,?_⟩
  rcases h with ⟨x,m,ref,old,data⟩ | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,_⟩
  · exact .inl ⟨x,m,ref,old,by simp [Cell.width,data]⟩
  · exact .inr ⟨z,m,root,ptr,gen,by rwa [tag,arm],by rwa [tag,arm],lt⟩

theorem Loan.read (h : Loan (view s) ns r v j w (some (slots info v j.val)))
    (decl : (d,1) ∈ slots info v j.val) (g : Good s.heap)
    (ready : Ready info s) (back : Backed s.heap ns) :
    Path.read s d r 1 = .ok s.heap w.val := by
  rcases h with ⟨x,m,ref,old,data⟩ | ⟨z,m,root,ptr,gen,tag,arm,fs,lt,val⟩
  · have b := back.valid _ m
    have rd := live_read g b ref (i := 1) (by simp [Cell.width,data])
    rw [← (show x.ptr = s.val r from ref.1),b.words 1 w (by simp [data])] at rd
    simp only [Path.read,show s.val r = x.ptr from ref.1.symm,rd]
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    have t : x.tag = v := tag
    have a : x.arm = j.val := arm
    rw [read_active (r := r) g ready h ptr gen root (by rwa [t,a]) (by rwa [t,a]) lt]
    exact congrArg (fun y : Word => Result.ok s.heap y.val) val

theorem ValueAt.head (h : ValueAt D u.start ss k p (x::xs)) : p = x.ptr := by
  cases h with
  | tree h => cases h; rfl
  | box | clo => rfl

theorem from_field (stock : Stock D (view s) ns ss rs xs)
    (obj : ValueAt D (view s).start ss k w.val xs) (back : Backed s.heap ns)
    (fresh : FreshName rs d) :
    Local D (view (Path.bind s d w.val (s.heap.epoch w.val))) ns rs d k := by
  let z := view (Path.bind s d w.val (s.heap.epoch w.val))
  have b : Stock D z ns ss rs xs := stock.keep rfl rfl (by
    intro a i m; exact ⟨put_ne (fresh a i m) _ _,put_ne (fresh a i m) _ _⟩)
  change Local D z ns rs d k
  unfold Local
  rw [show z.val d = w.val from put_at _ _ _,show z.gen d = s.heap.epoch w.val from put_at _ _ _]
  refine ⟨ss,xs,b,obj,⟨?_,?_⟩,w.isLt⟩
  · intro y rest e
    subst xs
    rw [obj.head]
    exact (back.valid _ (stock.present (by simp))).gen
  · intro y m eq
    rw [← eq]
    exact (back.valid _ (stock.shared m)).gen

theorem load_step (h : Opened D (view s) ns rs r v j k (some (slots info v j.val)))
    (decl : (d,1) ∈ slots info v j.val) (fresh : FreshName rs d) (ne : r ≠ d)
    (g : Good s.heap) (ready : Ready info s) (back : Backed s.heap ns)
    (step : Step c s (.ins (.set d (.load (.var r) 8))::tail) t l) :
    l = tail ∧ Local D (view t) ns rs d k ∧ Field info (view t) ns d r 8 := by
  obtain ⟨_,ss,xs,w,stock,obj,loan⟩ := h
  have rd := loan.read decl g ready back
  cases step with
  | set e =>
    simp [setExp,rd,next] at e
    subst t
    refine ⟨rfl,from_field stock obj back fresh,?_⟩
    have f := loan.field decl
    simpa [Field,Ref,view,Path.bind,put_ne ne] using f

theorem Stock.forest (h : Stock D u ns ss rs xs) (a : Facts) (eq : a.roots = rs) :
    Forest D.defs u a ns := by
  obtain ⟨ys,t,m,lin⟩ := h.rest
  exact ⟨ys,eq.symm ▸ t,m,(List.pairwise_append.mp lin).2.1⟩

end Surface.Wasm.Memory.Path.LinearIR
