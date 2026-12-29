import Yuta.Surface.WasmMemory.Contracts
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
variable {x : Cell} {j w : Word} {info : IR.Info} {fs : Option (List (Nat × Nat))}

theorem relocate (loc : Local D u ns rs r k)
    (st : z.start = u.start) (ent : z.entry = u.entry)
    (keep : ∀ a i, (a,i) ∈ rs → z.val a = u.val a ∧ z.gen a = u.gen a)
    (val : z.val d = u.val r) (gen : z.gen d = u.gen r) : Local D z ns rs d k := by
  obtain ⟨ss,xs,h,obj,cur,small⟩ := loc
  unfold Local
  rw [val,gen]
  exact ⟨ss,xs,h.keep st ent keep,by rwa [st],cur,small⟩

theorem join_step (loc : Local D (view s) ns rs r k) (fresh : FreshName rs d)
    (step : Step c s (.join [d] [.var r]::tail) t l) :
    l = tail ∧ Local D (view t) ns rs d k := by
  cases step
  refine ⟨rfl,relocate loc rfl rfl ?_ (put_at _ _ _) (put_at _ _ _)⟩
  intro a i h
  exact ⟨put_ne (fresh a i h) _ _,put_ne (fresh a i h) _ _⟩

theorem no_reclaim {p gen : Nat} {h : Heap} {j : Nat}
    (e : tag s.heap p gen [] = .ok h j) : h = s.heap := by
  unfold tag at e
  split at e <;> try contradiction
  next =>
    simp [reclaim,tagWidth] at e
    exact e.1.symm
  next bad => exact False.elim (bad _ _ e)

theorem scalar_step {key : String} {ys : List Value}
    (loc : Local D (view s) ns rs r (.shared key)) (fresh : FreshName rs v)
    (ne : r ≠ v) (site : widths c.plan v r = [])
    (step : Step c s (.ins (.set v (.tag (.var r)))::tail) t l) :
    l = tail ∧ Local D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail))
      rs r (.shared key) := by
  cases step with
  | set ok =>
    simp only [setExp,openTag,site,next] at ok
    split at ok <;> try contradiction
    next h j e =>
      cases ok
      have same := no_reclaim (s := s) e
      subst h
      simp only [update,site,ne_eq,not_true_eq_false,and_false,↓reduceIte]
      refine ⟨trivial,relocate loc rfl rfl ?_ (put_ne ne _ _) (put_ne ne _ _)⟩
      intro a i h
      exact ⟨put_ne (fresh a i h) _ _,put_ne (fresh a i h) _ _⟩

theorem direct_step {id : Nat} {ys : List Value} {out : Kind}
    (abi : Direct D api c.invoke id [k] [out]) (calls : CallEffects api c.invoke)
    (g : Good s.heap) (back : Backed s.heap ns)
    (loc : Local D (view s) ns rs r k) (fresh : FreshName rs d)
    (step : Step c s (.ins (.call [d] id [.var r])::tail) t l)
    (ans : Answer c s ys (.ins (.call [d] id [.var r])::tail)) :
    l = tail ∧ Local D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.call [d] id [.var r])::tail)) rs d out := by
  obtain ⟨h,e⟩ := ans
  change c.invoke s.heap ⟨id,[(s.val r,s.gen r)],false⟩ = .ok (h,ys) at e
  obtain ⟨ss,xs,b,v,cur,lt⟩ := loc
  obtain ⟨rest,roots,sub,lin⟩ := b.rest
  have input : Tuple D s.heap.start ns [k] [(s.val r,s.gen r)] xs := by
    rw [← List.append_nil xs]
    exact .cons ⟨ss,b.shared,b.publicCells,b.present,v,cur,lt⟩ .nil
  obtain ⟨st,gained,output,ex⟩ := abi.reply g back input (List.pairwise_append.mp lin).1 e
  obtain ⟨keep,sep⟩ := ex.frame g back
    (calls.returned g back (abi.domain input) rfl e) output.present sub lin
  have ent := (calls.success.effect g e).2.entry
  cases output with
  | @cons _ y left _ _ _ data more =>
    cases more
    obtain ⟨pub,m,publicCells,inc,obj,current,small⟩ := data
    rw [List.append_nil] at sep
    cases step with
    | direct ok =>
      simp only [call,eval,List.map_cons,List.map_nil,e,release,next] at ok
      cases ok
      refine ⟨rfl,pub,left,⟨m,publicCells,inc,rest,?_,keep,?_⟩,?_,?_,?_⟩
      · exact roots_keep (D := D) roots st fun a i p =>
          ⟨put_ne (fresh a i p) _ _,put_ne (fresh a i p) _ _⟩
      · change Linear h.entry _
        rw [ent]; exact sep
      · simpa only [view,assign,List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,
          List.foldl_nil,Path.bind,put_at] using obj
      · simpa only [view,assign,List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,
          List.foldl_nil,Path.bind,put_at] using current
      · simpa only [view,assign,List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,
          List.foldl_nil,Path.bind,put_at] using small

theorem imm_step {key : String} {ys : List Value}
    (loc : Local D (view s) ns rs r (.imm key)) (fresh : FreshName rs v)
    (g : Good s.heap) (step : Step c s (.ins (.set v (.tag (.var r)))::tail) t l) :
    l = tail ∧ Local D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail))
      rs v .num := by
  obtain ⟨ss,xs,b,obj,_,lt⟩ := loc
  cases obj with
  | imm small =>
    have old := Nat.lt_of_lt_of_le small (Nat.le_trans g.table g.entry)
    cases step with
    | set e =>
      simp only [setExp,openTag,Memory.immediate g (show s.val r < s.heap.start from small),next] at e
      cases e
      have no : ¬ (view s).entry ≤ (view s).val r := Nat.not_le_of_lt old
      simp only [update,no,false_and,↓reduceIte]
      obtain ⟨rest,h,m,lin⟩ := b.rest
      refine ⟨trivial,[],[],⟨by simp,by simp,by simp,rest,?_,m,lin⟩,?_,by simp [CurrentAt],?_⟩
      · refine roots_keep (D := D) h rfl ?_
        intro a i p
        exact ⟨put_ne (fresh a i p) _ _,put_ne (fresh a i p) _ _⟩
      · exact .num
      · simpa [view,afterTag,Path.bind,put_at] using lt

theorem switch_local (loc : Local D (view s) ns rs r k) (info : IR.Info) (w : Operand) (j : Nat) :
    Local D (view (Path.arm info s w j)) ns rs r k := by
  cases w <;> exact relocate loc rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩) rfl rfl

theorem scalar_field {q : Nat} {info : IR.Info}
    (f : Field info (view s) ns r q 8) (fresh : q ≠ v)
    (site : widths c.plan v r = [])
    (step : Step c s (.ins (.set v (.tag (.var r)))::tail) t l) :
    Field info (view t) ns r q 8 := by
  cases step with
  | set ok =>
    simp only [setExp,openTag,site,next] at ok
    split at ok <;> try contradiction
    next h j e =>
      cases ok
      have same := no_reclaim (s := s) e
      subst h
      simpa [Field,Ref,view,Path.bind,afterTag,put_ne fresh,tagWidth] using f

end Surface.Wasm.Memory.Path.LinearIR
