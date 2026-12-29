import Yuta.Surface.WasmMemory.SharedFields
import Yuta.Surface.WasmMemory.Dispatch
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : Receipt} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {abi : Targets} {l : List Task}

theorem plain_arm {w : Operand} {j n : Nat} (plain : Plain ms w)
    (ok : Pool.arm ts a w n j = .ok b) (res : Resource D ts a (view s) ns Γ ms) :
    Resource D ts b (view (Path.arm c.info s w j)) ns Γ ms := by
  obtain ⟨ss,xs,locals,saved,stock⟩ := res
  unfold Resource
  rw [arm_roots ok]
  cases w with
  | const => exact ⟨ss,xs,locals,saved,stock⟩
  | var => exact ⟨ss,xs,locals.keep rfl (fun _ _ _ => ⟨rfl,rfl⟩),
      saved.shift (arm_shift c.info j) plain,stock.keep rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩)⟩

theorem advance (info : c.info = ts.info) (calls : Calls (layout ts.defs) abi api c.invoke) (code : Program abi ts Γ a ms l)
    (constants : BoundedConstants ts.defs s.heap.start) (words : Bounds s)
    (res : Resource D ts a (view s) ns Γ ms)
    (safe : Safe c s) (back : Backed s.heap ns) (step : Step c s l t tail)
    (answer : Answer api c s ns ys l) (auditOk : audit ts a s l = .ok b) (record : Recorded c.plan b) :
    mark abi D ts b tail (view t) (update c.plan api (view s) ns (view t) ys l) := by
  induction code with
  | reorder _ p _ ih => exact ih (res.permute p) step answer auditOk
  | @make Γ a b m j d args key _ notes _ nd clear tag size ok track next _ =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨st,small⟩ := make_bounds safe.1 words (by simp) (by simpa using size) e
      obtain ⟨_,_,placed,_⟩ := transfer_set (v := d) (e := .make (.const j::args) key)
        (api := api) (a := a) (rest := tail) safe.1 back ⟨by simp,by simpa using size⟩ e
      have new := res.make (api := api) (tail := tail) (ys := ys) clear e
        (make_forest constants words tag size nd ok res.forest safe.1 back e)
      obtain ⟨ss,xs,locals,saved,stock⟩ := new
      cases saved
      exact ⟨by simpa [view,st] using constants,small,_,_,next,ss,[],locals,
        track.saved (api := api) (tail := tail) (ys := ys) clear words e placed,stock⟩
  | tag _ nd root decl clear avoid fresh ne ok next =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      have source := tag_source_live (ts := ts) res.forest safe.1 root
      obtain ⟨ss,xs,locals,saved,stock⟩ := res
      have shift := tag_shift (ns := ns) (api := api) (ys := ys) (tail := tail) back source e
      obtain ⟨⟨row,sel,children,ws,bank,ch,loan⟩,st,bound⟩ :=
        unbox (api := api) (ys := ys) (tail := tail) nd root decl (record.cell ok root decl) fresh ne stock safe.1 back e
      refine ⟨by simpa [view,st] using constants,?_,_,_,next,ss,_,locals.shift shift clear,
        .pending sel ch loan (saved.shift shift avoid),?_⟩
      · intro q; exact (bound q).elim (fun x => x) (fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h) (words q))
      · rw [scan_open root ok]; exact bank
  | @choose _ a _ r v _ _ _ _ _ avoid size arms _ =>
    obtain ⟨ss,xs,locals,saved,stock⟩ := res
    cases saved with
    | @pending _ _ rows row ws left rest right hit ch loan saved =>
      have eq := actual_arm (s := s) size hit
      cases step with
      | choose picked =>
        simp only [audit,eq] at auditOk
        rw [eq] at picked
        rw [eq,info]
        have payload : Payload ts.defs (view s) ns a.roots r v (s.val v) row none ss right :=
          ⟨left,ws,stock,ch,loan⟩
        obtain ⟨_,_,bank,ch',loan'⟩ := payload.activate ts.info
        refine ⟨constants,words,_,_,arms _ _ _ _ _ hit picked auditOk,ss,_,
          locals.keep rfl (fun _ _ _ => ⟨rfl,rfl⟩),
          .active ch' loan' (saved.shift (arm_shift ts.info _) avoid),?_⟩
        rw [arm_roots auditOk]; exact bank
  | @branch _ a _ r v _ _ _ avoid size arms _ =>
    obtain ⟨ss,xs,locals,saved,stock⟩ := res
    cases saved with
    | @pending _ _ rows row ws left rest right hit ch loan saved =>
      have eq := actual_arm (s := s) size hit
      cases step with
      | endCase picked =>
        simp only [audit,eq] at auditOk
        rw [eq] at picked
        rw [eq,info]
        have payload : Payload ts.defs (view s) ns a.roots r v (s.val v) row none ss right :=
          ⟨left,ws,stock,ch,loan⟩
        obtain ⟨_,_,bank,ch',loan'⟩ := payload.activate ts.info
        refine ⟨constants,words,_,_,arms _ _ _ _ hit picked auditOk,ss,_,
          locals.keep rfl (fun _ _ _ => ⟨rfl,rfl⟩),
          .active ch' loan' (saved.shift (arm_shift ts.info _) avoid),?_⟩
        rw [arm_roots auditOk]; exact bank
  | @load Γ a ms _ r v j row i k d _ _ _ avoid clear field kind decl fresh ne ok learn next _ =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨ss,xs,locals,saved,stock⟩ := res
      cases saved with
      | @active _ _ _ _ ws left _ right ch loan saved =>
        have payload : Payload ts.defs (view s) ns a.roots r v j row
            (some (slots ts.info v j)) ss right := ⟨left,ws,stock,ch,loan⟩
        obtain ⟨⟨_,_,bank,ch',loan'⟩,bound⟩ :=
          payload.load kind decl fresh ne safe.1 (info ▸ safe.2) back e
        have lt : i < ws.length := by rw [ch.length]; exact (List.getElem?_eq_some_iff.mp kind).choose
        have slot := loan i _ (List.getElem?_eq_getElem lt)
        have rd := slot.read decl safe.1 (info ▸ safe.2) back
        have loc := learn.locals clear locals saved slot back stock.shared
        simp [setExp,rd,Path.next] at e
        subst t
        refine ⟨constants,?_,_,_,next,ss,_,loc,
          .active ch' loan' (saved.shift bind_shift avoid),?_⟩
        · intro q; exact (bound q).elim (fun x => x) (fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h) (words q))
        · rw [scan_read field ok]; exact bank
  | join _ avoid clear fresh apart nd ok next =>
    cases step
    simp only [audit,ok] at auditOk
    cases auditOk
    exact ⟨by simp only [view,(assign_eq _ _ _).1]; exact constants,assign_bounds words,_,_,next,
      res.join constants avoid clear fresh apart nd ok⟩
  | @closure Γ a b ms j d args _ _ nd clear tag size ok decl next _ =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨st,small⟩ := make_bounds safe.1 words (by simp) (by simpa using size) e
      obtain ⟨_,_,placed,_⟩ := transfer_set (v := d) (e := .make (.const j::args) none) (api := api) (a := a) (rest := tail)
        safe.1 back ⟨by simp,by simpa using size⟩ e
      have new := res.make (api := api) (tail := tail) (ys := ys) clear e
        (make_forest constants words tag size nd ok res.forest safe.1 back e)
      obtain ⟨ss,xs,locals,saved,stock⟩ := new
      refine ⟨by simpa [view,st] using constants,small,_,_,next,ss,xs,locals,
        .target ?_ saved,stock⟩
      intro x m ref
      let nums := (Operand.const j::args).map (fun op => (arg (view s) op).1)
      let y := freshCell ((view t).val d) ((view t).gen d) nums
      have eq : x = y := bank_unique placed.unique m (List.mem_cons_self) ref.1
      subst x
      exact ⟨word j,args.map (fun op => word (arg (view s) op).1),
        by simp [y,nums,freshCell,arg,reword,Function.comp_def],by simp,decl⟩
  | ptr _ nd root clear dest ok next =>
    simp only [audit,ok] at auditOk
    cases auditOk
    obtain ⟨rfl,st,bound,new⟩ := dispatch (ys := ys) calls words safe.1 back res nd root clear (record.ptr ok root) dest ok step
    exact ⟨by simpa [view,st] using constants,bound,_,_,next,new⟩
  | @direct _ a b t ms ds id args input output _ _ nd _ target moved clear dest ok next _ =>
    cases step with
    | direct success =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨ys,bs⟩ := ys
      obtain ⟨h,e,reg,placed,post⟩ := answer
      change c.invoke s.heap ⟨id,args.map (arg (view s)),false⟩ = .ok (h,ys) at e
      have same : eval s = arg (view s) := by funext op; cases op <;> rfl
      simp only [call,same,e,release,Path.next] at success
      cases success
      obtain ⟨_,roots,sub,lin⟩ := res.forest
      obtain ⟨spent,rest,inp,remaining,p⟩ := move_args (u := view s) constants words moved nd roots sub
      have separated := linear_perm p lin
      obtain ⟨st,gained,output,ex⟩ := (calls.direct _ _ _ target).reply safe.1 back reg constants inp
        (List.pairwise_append.mp separated).1 e placed post
      obtain ⟨keep,sep⟩ := ex.frame (rest := rest) safe.1 back
        placed output.present
        (fun _ m => sub (p.mem_iff.mp (List.mem_append_right spent m))) separated
      have ent := (calls.success.effect safe.1 e).2.entry
      let z := {barrier s with heap := h}
      have old : Roots ts.defs (view z) t.roots rest :=
        roots_keep (D := layout ts.defs) remaining st (fun _ _ _ => ⟨rfl,rfl⟩)
      rw [← ent] at sep
      obtain ⟨small,forest⟩ := install (s := z) words dest output old keep sep
      obtain ⟨ss,_,locals,_,stock⟩ := res
      have shared : ss ⊆ bs := by
        intro x m
        apply ex.kept x (stock.shared m)
        left
        intro mem
        have own := roots.internal x (p.mem_iff.mp (List.mem_append_left _ mem))
        rw [stock.publicCells _ m] at own; contradiction
      refine ⟨by simp only [view,(assign_eq _ _ _).1,st]; exact constants,small,_,_,next,
        ss,[],?_,.nil,shared,stock.publicCells,by simp,?_⟩
      · exact Locals.assign (s := z) (ys := ys)
          (locals.keep st (fun _ _ _ => ⟨rfl,rfl⟩)) clear (congrArg Heap.start (assign_eq ds ys z).1) rfl rfl
      simp only [view,(assign_eq _ _ _).1] at forest ⊢; exact forest
  | @split _ _ _ w cs _ _ _ plain arms _ =>
    cases step with
    | choose hit =>
      cases w <;> exact ⟨constants,words,_,_,arms _ _ _ _ hit auditOk,
        plain_arm (c := c) (n := cs.length) plain auditOk res⟩
  | @cases _ _ _ w cs _ plain arms _ =>
    cases step with
    | endCase hit =>
      cases w <;> exact ⟨constants,words,_,_,arms _ _ _ hit auditOk,
        plain_arm (c := c) (n := cs.length) plain auditOk res⟩
  | done | tail | again => cases step
  | @bin _ _ _ d op x y _ _ clear avoid fresh ok next _ =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      simp only [setExp] at e
      split at e <;> try contradiction
      next n eq =>
        cases e
        have lt : (eval s x).1 < modulus := by
          cases x with
          | var => exact words _
          | const n => exact (word n).isLt
        exact ⟨constants,bind_bound (g := 0) words (op_bound lt eq),_,_,next,res.bind clear avoid fresh⟩
  | @copy Γ a b ms d r k _ _ shared clear avoid fresh ok roots next _ =>
    cases step
    simp only [audit,ok] at auditOk
    cases auditOk
    obtain ⟨ss,xs,locals,saved,bank⟩ :=
      res.bind (x := s.val r) (g := s.gen r) clear avoid fresh
    refine ⟨constants,bind_bound (g := s.gen r) (d := d) words (words r),_,_,next,ss,xs,?_,saved,?_⟩
    · intro q name m
      rcases List.mem_cons.mp m with eq | mem
      · cases eq
        simp only [view,assign,List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,List.foldl_nil,
          List.map_cons,List.map_nil,eval,Path.bind,put_at]
        have both := locals r k shared
        simpa only [view,Path.bind,put_ne (clear r k shared)] using both
      · exact locals q name mem
    · rw [roots]; exact bank
  | @scalar _ _ _ r v _ _ _ shared clear avoid fresh scalar next _ =>
    cases step with
    | set e =>
      simp only [audit,scan,scalar,↓reduceIte] at auditOk
      cases auditOk
      have hit := record.shared v (by simp) r
      simp only [setExp,openTag,hit,Path.next] at e
      split at e <;> try contradiction
      next h j eq =>
        cases e
        have lt := scalar_bound safe.1 eq
        have same := no_reclaim eq
        subst h
        simp only [update,hit,ne_eq,not_true_eq_false,and_false,↓reduceIte]
        obtain ⟨ss,xs,locals,saved,bank⟩ := res.bind (x := j) (g := 0) clear avoid fresh
        have no : (tagWidth [] j).isSome = false := by simp [tagWidth]
        simp only [afterTag,no,Bool.and_false,Bool.false_eq_true,↓reduceIte]
        exact ⟨constants,bind_bound (g := 0) words lt,_,_,next,ss,xs,locals,saved,bank⟩

theorem derived {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) (planEq : c.plan = cert.plan)
    (pop : Populated ts f sig) (info : c.info = ts.info) (calls : Calls (layout ts.defs) abi api c.invoke) : Typing ts c api (along ts f sig (mark abi D ts)) := by
  refine recorded_typing accepted planEq pop (fun h => shape calls h) ?_
  intro a k s ns b t l ys assigned safe back step auditOk answer record
  obtain ⟨constants,words,_,_,code,res⟩ := assigned
  exact advance info calls code constants words res safe back step answer auditOk record

theorem safe_body {id : Nat} {f : Body} {sig : Signature} {cert : Certificate} {fault : Fault}
    (accepted : localPlan ts id f sig = .ok cert)
    (planEq : c.plan = cert.plan) (info : c.info = ts.info) (pop : Populated ts f sig)
    (calls : Calls (layout ts.defs) abi api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (regCalls : api.required ⊆ s.heap.sizes)
    (constants : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (bindRow : Facts.bindRow {} (List.range f.params) sig.args = .ok a)
    (code : Program abi ts Γ a [] (tasks (f.code,f.last)))
    (input : Forest ts.defs (view s) a ns) (shared : ss ⊆ ns)
    (publicCells : ∀ x ∈ ss, x.privateCell = false)
    (locals : Locals D (view s) ss Γ) : ¬ Fails c f s (.violation fault) := by
  refine no_violation accepted planEq info pop (derived (D := D) accepted planEq pop info calls)
    calls.toCallEffects entry clean back reg regCalls ?_
  intro b e
  rw [bindRow] at e; cases e
  exact ⟨.start bindRow,constants,words,_,_,code,ss,[],locals,.nil,shared,publicCells,by simp,input⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
