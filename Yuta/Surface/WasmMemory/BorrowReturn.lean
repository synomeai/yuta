import Yuta.Surface.WasmMemory.WorkerProgress

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

-- A closed collection of recursive types may have arbitrary sharing
-- of numeric words, but no erased pointer fields.
def covered (keys : List String) : IR.Kind → Bool
  | .num | .byte => true
  | .data key true => keys.contains key
  | _ => false

def complete (D : Schema) (keys : List String) :=
  keys.all fun key => (D.shapes.lookup key).any fun rs =>
    rs.all fun row => row.all (covered keys)

-- A worker's erased signature preserves neither the graph of a shared
-- field nor the generation of an erased result. State these gaps only
-- at the missing positions, without requiring an owned edge to be live.
inductive Gaps (D : Schema) (base : Nat) (ns : Bank) : IR.Kind → Nat → Prop where
  | num {n} : Gaps D base ns .num n
  | byte {n} : Gaps D base ns .byte n
  | erased {k : IR.Kind} {n : Nat} (opaqueSlot : k.root = none) (value : Graph D base ns k n) :
      Gaps D base ns k n
  | known {key n keys} (closed : complete D keys = true) (m : key ∈ keys) :
      Gaps D base ns (.data key true) n
  | owned {key n}
      (fields : ∀ x ∈ ns, x.ptr = n → ∀ (j : Word) (ws : List Word) rows row,
        x.data = j::ws → D.shapes.lookup key = some rows → rows[j.val]? = some row →
        ∀ (i : Nat) kind (w : Word), row[i]? = some kind → ws[i]? = some w →
          Gaps D base ns kind w.val) : Gaps D base ns (.data key true) n

def Missing (D : Schema) (base : Nat) (ns : Bank) (k : IR.Kind) (v : Value) :=
  Gaps D base ns k v.1 ∧ (k.root = none → ∀ x ∈ ns, x.ptr = v.1 →
    (k matches .data .. | .clo _) → x.gen = v.2)

def Projected (D : Schema) (defs : Pool.Shapes) :=
  ∀ key, defs.lookup key = (D.shapes.lookup key).map (fun rs => rs.map fun r => r.map IR.Kind.root)

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


variable {defs : Pool.Shapes} {base : Nat} {xs : Bank}

theorem Gaps.word {n} (g : Gaps D base ns k n) (unowned : k.root = none) :
    Graph D base ns k n := by
  cases g with
  | num => exact .num
  | byte => exact .byte
  | erased _ value => exact value
  | known | owned => contradiction

theorem complete_gap {keys n} (check : complete D keys = true) (ok : covered keys k = true) :
    Gaps D base ns k n := by
  cases k with
  | byte => exact .byte
  | num => exact .num
  | data key own =>
    cases own with
    | false => contradiction
    | true => exact .known check (by simpa [covered] using ok)
  | _ => contradiction

theorem recover_tree {key n} (decl : Projected D defs)
    (tree : Tree defs base (.cell key) n xs)
    (sub : xs ⊆ ns) (gaps : Gaps D base ns (.data key true) n) :
    Graph D base ns (.data key true) n := by
  suffices ∀ name, Pool.Root.cell key = .cell name → xs ⊆ ns →
      Gaps D base ns (.data name true) n → Graph D base ns (.data name true) n from
    this key rfl sub gaps
  apply Tree.rec (motive_1 := fun root n xs _ => ∀ name, root = .cell name → xs ⊆ ns →
      Gaps D base ns (.data name true) n → Graph D base ns (.data name true) n)
    (motive_2 := fun row ws xs _ => ∀ ks : List IR.Kind, row = ks.map IR.Kind.root → xs ⊆ ns →
      (∀ (i : Nat) kind (w : Word), ks[i]? = some kind → ws[i]? = some w →
        Gaps D base ns kind w.val) → Edges D base ns ks ws) (t := tree)
  · intro name j sm empty k eq _ _
    cases eq
    simp only [Pool.immediate,beq_iff_eq] at empty
    obtain ⟨rows,shape,hit⟩ := Option.bind_eq_some_iff.mp empty
    rw [decl] at shape
    obtain ⟨rs,sh,rfl⟩ := Option.map_eq_some_iff.mp shape
    rw [List.getElem?_map] at hit
    obtain ⟨row,tag,eq⟩ := Option.map_eq_some_iff.mp hit
    exact .imm sm sh (by rwa [show row = [] by simpa using eq] at tag)
  · intro name rows j row x ws children shape tag ne data own fields ih k eq incl g
    cases eq
    rw [decl] at shape
    obtain ⟨rs,sh,rfl⟩ := Option.map_eq_some_iff.mp shape
    rw [List.getElem?_map] at tag
    obtain ⟨ks,hit,rfl⟩ := Option.map_eq_some_iff.mp tag
    have mem := incl List.mem_cons_self
    cases g with
    | erased bad => contradiction
    | known closed member =>
      have all := List.all_eq_true.mp closed _ member
      rw [sh] at all
      have rowOK := List.all_eq_true.mp (show rs.all _ = true from all) _ (List.mem_of_getElem? hit)
      have edges := ih ks rfl (fun _ m => incl (List.mem_cons_of_mem _ m))
        fun _ _ _ get _ => complete_gap closed (List.all_eq_true.mp rowOK _ (List.mem_of_getElem? get))
      exact .node mem data (.data sh hit (by simpa using ne)) edges.1 edges.2
    | owned missing =>
      have edges := ih ks rfl (fun _ m => incl (List.mem_cons_of_mem _ m))
        (missing x mem rfl j ws rs ks data sh hit)
      exact .node mem data (.data sh hit (by simpa using ne)) edges.1 edges.2
  · intros; contradiction
  · intro ks eq
    cases ks with
    | nil => simp [Edges]
    | cons => contradiction
  · intro row ws xs w tail ih ks eq inc gaps
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨root,rest⟩ := List.cons.inj eq
      have more := ih ks rest inc fun i a b => gaps (i+1) a b
      refine ⟨congrArg Nat.succ more.1,?_⟩
      intro i a b hit read
      cases i with
      | zero => cases hit; cases read; exact (gaps 0 _ _ rfl rfl).word root.symm
      | succ => exact more.2 _ _ _ hit read
  · intro key row ws xs ys w head tail hih tih ks eq inc gaps
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨root,rest⟩ := List.cons.inj eq
      obtain ⟨left,right⟩ := List.append_subset.mp inc
      have more := tih ks rest right fun i a b => gaps (i+1) a b
      refine ⟨congrArg Nat.succ more.1,?_⟩
      intro i a b hit read
      cases i with
      | zero =>
        cases hit; cases read
        cases k <;> simp [IR.Kind.root] at root
        next name own =>
          cases own <;> simp at root
          subst name; exact hih _ rfl left (gaps 0 _ _ rfl rfl)
      | succ => exact more.2 _ _ _ hit read

theorem recover_one (decl : Projected D defs) (world : World h ns)
    (datum : Datum (layout defs) h.start ns (erased k.root) v xs)
    (missing : Missing D h.start ns k v) : Typed D h.start ns k v := by
  obtain ⟨_,_,_,inc,val,cur,lt⟩ := datum
  by_cases eq : k.root = none
  · exact ⟨missing.1.word eq,lt,missing.2 eq⟩
  cases k <;> try contradiction
  next key own =>
    cases own with
    | false => contradiction
    | true =>
      cases val with
      | tree tr =>
        refine ⟨recover_tree decl tr inc missing.1,lt,?_⟩
        intro x m ptr _
        have sub := inc
        generalize e : v.1 = p at tr
        cases tr with
        | imm sm =>
          exact False.elim (Nat.not_lt_of_ge (lower world.good world.back m) (by rwa [ptr,e]))
        | cell =>
          have same := bank_unique world.back.unique m (sub List.mem_cons_self) (ptr.trans e)
          subst x; exact cur.1 _ _ rfl

theorem recover (decl : Projected D defs) (world : World h ns)
    (tuple : Tuple (layout defs) h.start ns ((ks.map IR.Kind.root).map erased) vs xs)
    (missing : Paired (Missing D h.start ns) ks vs) : Values D h.start ns ks vs := by
  induction missing generalizing xs with
  | nil => exact .nil
  | cons hd _ ih =>
    cases tuple with
    | cons datum tail => exact .cons (recover_one decl world datum hd) (ih tail)

-- Publication changes only the ghost flag. All prior ordinary records
-- stay present, including captured values not passed to the worker.
theorem resume_worker {spent} (decl : Projected D defs)
    (prev : Old h spent)
    (reply : Reply defs h ns spent [] (ks.map IR.Kind.root) u vs)
    (missing : ∀ bs gained, Flow h ns u bs → Backed u bs →
      Tuple (layout defs) u.start bs ((ks.map IR.Kind.root).map erased) vs gained →
      Exchange h ns spent bs gained → Paired (Missing D u.start bs) ks vs) :
    Answer D h (ns.map publish) ks (.ok (u,vs)) := by
  obtain ⟨bs,gained,g,placed,tuple,ex⟩ := reply.witness
  have after := front placed
  have values := recover decl ⟨g.good,after⟩ tuple (missing bs gained g after tuple ex)
  have sub : ns ⊆ bs := by
    intro x m
    by_cases mem : x ∈ spent
    · exact ex.kept x m (.inr (prev x mem))
    exact ex.kept x m (.inl mem)
  exact ⟨_,⟨⟨g.good,published after⟩,g.frame,g.start,g.sizes,List.map_subset _ sub⟩,
    values.publishAll⟩

theorem complete_result {keys spent} (decl : Projected D defs)
    (prev : Old h spent) (closed : complete D keys = true) (out : ks.all (covered keys) = true)
    (reply : Reply defs h ns spent [] (ks.map IR.Kind.root) u vs) :
    Answer D h (ns.map publish) ks (.ok (u,vs)) := by
  apply resume_worker decl prev reply
  intro bs gained _ _ tuple ex
  clear reply ex
  induction ks generalizing vs gained with
  | nil => cases tuple; exact .nil
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp out
    cases tuple with
    | cons head tail =>
      refine .cons ⟨complete_gap closed first,?_⟩ (ih rest _ tail)
      cases k with
      | data _ own => cases own <;> intros <;> contradiction
      | _ => intros; contradiction

-- This applies both to the empty footprint from middle and to repeated
-- external trees from crossing. There is no hypothesis on nested calls.
theorem worker_answer {w : Workers} {p : UnpackTable} {env : Nat → Env}
    {sig : Pool.Signature} {ss spent keys out}
    (table : w.CheckedFor env) (route : w.Forward env) (valid : p.Valid w.abi)
    (boundary : w.FromBorrow i h vs sig w.dataLayout (env i) ns ss)
    (tuple : Tuple (layout w.defs) h.start ns (sig.args.map erased) vs spent)
    (old : Old h spent)
    (decl : Projected D w.defs) (result : sig.result = ks.map IR.Kind.root)
    (closed : complete D keys = true) (known : ks.all (covered keys) = true)
    (ev : Workers.Eval w p (.enter i h vs) out) :
    Answer D h (ns.map publish) ks out := by
  have input : w.Input i h vs sig ns spent [] :=
    ⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
      by simpa using boundary.backed,tuple,old.linear⟩
  have reads := Workers.forward table route valid boundary.publicCells ev
    (show Workers.Sources w p env ss (.enter i h vs) from
      ⟨boundary.locals,sig,ns,spent,[],input,boundary.shared⟩)
  have answer := Workers.sound_shared table valid ev boundary.publicCells reads
    sig ns spent [] input boundary.shared
  change Workers.ReturnedTo w h ns spent [] sig.result out at answer
  rw [result] at answer
  cases out with
  | error => exact answer
  | ok pair =>
    obtain ⟨t,ys⟩ := pair
    exact complete_result decl old closed known answer

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
