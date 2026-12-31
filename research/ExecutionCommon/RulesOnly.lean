import DerivationIR

/-! Original kernel acceptance, followed by direct projections from the
expanded source. Proof indices disappear. No target algebra or saved plan. -/
namespace RulesOnly
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Param Generate Arena Arena.Pop
open YutaUsage (Grant)
variable {D : Fams} {d : Surface.Kernel} {t a e : Expr}

-- The original term is the only data in a successful result.
abbrev Input (d : Surface.Kernel) (t a : Expr) :=
  { e : Expr // Whole d.module.items ∧ d.accepts t a = true ∧ e = Entry d t }

def check (d : Surface.Kernel) (t a : Expr) : Option (Input d t a) :=
  if w : d.module.items.all (·.body.isSome) then
    if ok : d.accepts t a then some ⟨Entry d t,List.all_eq_true.mp w,ok,rfl⟩ else none
  else none

theorem accepts : (check d t a).isSome = true ↔ Whole d.module.items ∧ d.accepts t a = true := by
  unfold check
  split
  · rename_i w
    rw [and_iff_right (show Whole d.module.items from List.all_eq_true.mp w)]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by intro e; cases e) (by assumption)
  · rename_i nw
    exact iff_of_false (by intro e; cases e) (fun h => nw (List.all_eq_true.mpr h.1))

theorem facts (x : Input d t a) :
    Checked d.fams x.val ∧ ∃ u, Spends (flat d.fams.sig) [] x.val u :=
  atCut x.property.2.1 x.property.1 (x.property.2.2.symm ▸ Star.refl)

def compute (x : Input d t a) (n : Nat) := UK2.computeAt n x.val
def order (x : Input d t a) := M1.Direct.body (.eval [] x.val)

theorem strong (x : Input d t a) : SN x.val := by
  obtain ⟨_,ty⟩ := (facts x).1.has
  exact d.log.tabled.table.2.ready.strong .nil ty

def normal (x : Input d t a) := M1.Total.nf x.val (strong x)

def single (tab : Tabled D) (z : Expr) (h : Has D.sig [] z) : Program :=
  (Direct.emit (Generate.ready tab) .nil z h).val.program

def fields (s : Sig) (go : ∀ z, Has s [] z → List Program) :
    (ms : List Grant) → (xs : List Expr) → (∀ z ∈ xs, Has s [] z) → List Program
  | m::ms,x::xs,h =>
    let rest := fields s go ms xs (fun z mem => h z (.tail _ mem))
    if m.live then go x (h x (.head _)) ++ rest else ⟨[],[]⟩ :: rest
  | _,_,_ => []

def emit (tab : Tabled D) : Nat → (z : Expr) → Has D.sig [] z → List Program
  | 0,z,h => [single tab z h]
  | n+1,.pack ty l r,h =>
    let bc := (pairModes (Generate.ready tab) .nil ty (packNeeds h).1).val
    fields D.sig (emit tab n) [bc.1,bc.2] [l,r] (by
      obtain ⟨_,_,_,_,_,jl,jr⟩ := (packNeeds h).2
      intro z mem; simp at mem
      rcases mem with rfl|rfl
      · exact ⟨_,jl⟩
      · exact ⟨_,jr⟩)
  | n+1,.intro k i xs,h =>
    match key : D.sig.find k with
    | none => False.elim (by obtain ⟨_,_,e,_⟩ := declNeeds h; rw [key] at e; contradiction)
    | some f =>
      match tag : f.shape.rows[i]? with
      | none => False.elim (by
          obtain ⟨_,_,e,r,_⟩ := declNeeds h
          cases e.symm.trans key; rw [tag] at r; contradiction)
      | some row =>
        let ms := modes k row
        if ms.isEmpty then [single tab _ h]
        else fields D.sig (emit tab n) ms xs (fieldsInv h key tag)
  | _+1,z,h => [single tab z h]

def programs (x : Input d t a) (n : Nat) := emit d.log.tabled n x.val (facts x).1.has
def program (x : Input d t a) := single d.log.tabled x.val (facts x).1.has
def run (x : Input d t a) := evaluateWith (Live.retire d.fams.sig) (program x)

open DerivationIR
theorem single_eq (tab : Tabled D) {z : Expr} (h : Has D.sig [] z) {tr u}
    (p : Paid (flat D.sig) [] z tr u) : single tab z h = tr.lower.program :=
  congrArg Frag.program ((Direct.emit (Generate.ready tab) .nil z h).property
    (fun _ _ k => ⟨_,k,.refl _⟩) p.tree.lower).symm

theorem fields_eq (tab : Tabled D) (n : Nat)
    (ih : ∀ z (h : Has D.sig [] z) {tr u}, Paid (flat D.sig) [] z tr u →
      emit tab n z h = DerivationIR.splitAt n tr)
    {ms xs ts u} (p : PaidArgs (flat D.sig) [] ms xs ts u)
    (h : ∀ z ∈ xs, Has D.sig [] z) :
    fields D.sig (emit tab n) ms xs h = scatter (DerivationIR.splitAt n) ms ts := by
  induction xs generalizing ms ts u with
  | nil => cases p; rfl
  | cons x xs rest =>
    cases p with
    | skip off q =>
      simp only [fields,scatter,off,Bool.false_eq_true,↓reduceIte,rest q]; rfl
    | keep on p q =>
      simp only [fields,scatter,on,↓reduceIte,rest q,ih _ _ p]

theorem emit_eq (tab : Tabled D) (n : Nat) (z : Expr) (h : Has D.sig [] z) {tr u}
    (p : Paid (flat D.sig) [] z tr u) : emit tab n z h = DerivationIR.splitAt n tr := by
  induction n generalizing z tr u with
  | zero => rw [emit,single_eq tab h p]; rfl
  | succ n ih =>
    have base := single_eq tab h p
    cases p with
    | pack j args =>
      rw [flatAct] at j
      rw [emit,DerivationIR.splitAt]
      have eq := (pairModes (Generate.ready tab) .nil _ (packNeeds h).1).property j
      simp only [← eq]
      exact fields_eq tab n ih args _
    | intro key tag args =>
      rw [emit,DerivationIR.splitAt]
      simp only [flat] at key
      split
      · simp_all
      · rename_i f found
        cases key.symm.trans found
        split
        · simp_all
        · rename_i row found
          cases tag.symm.trans found
          simp only [modes]
          split
          · rename_i c; simp only [c,↓reduceIte,base]; rfl
          · rename_i c; simp only [c]; exact fields_eq tab n ih args _
    | imm e => cases e <;> rw [emit,base] <;> first | rfl | intros; contradiction
    | _ => rw [emit,base] <;> first | rfl | intros; contradiction

-- Existing usage derivations suffice. No call to a reference compiler.
theorem paid (x : Input d t a) :
    ∃ u tr, Spends (flat d.fams.sig) [] x.val u ∧
      Paid (flat d.fams.sig) [] x.val tr u ∧ program x = tr.lower.program ∧
      ∀ n, programs x n = DerivationIR.splitAt n tr := by
  obtain ⟨u,sp⟩ := (facts x).2
  obtain ⟨tr,p⟩ := erasePaid (by simp [flat,d.log.tabled.table.2.closed]) sp
  exact ⟨u,tr,sp,p,single_eq _ _ p,fun n => emit_eq _ n _ _ p⟩

theorem serial (x : Input d t a) :
    programs x 0 = [program x] ∧
    (∃ hist b f, SoundBook d.fams.sig b ∧
      Conserve.Conserved (program x) hist (shareAt d.fams.sig b.ty) f) ∧
    ∃ s v y, OwnedStore s ∧ Conserve.Scoped s v ∧
      Live.ResultOf d.fams.sig (program x) s v y ∧ Star x.val y ∧ Star y (normal x) ∧
      (∃ n, ∀ m ≥ n, run x m = some (s,v)) ∧
      (∃ n, ∀ m ≥ n, compute x m = .ok (normal x)) := by
  obtain ⟨u,tr,_,p,eq,_⟩ := paid x
  have gen : Prepared d t a tr :=
    ⟨x.property.1,x.property.2.1,x.val,u,by rw [x.property.2.2]; exact .refl,p⟩
  obtain ⟨hist,_,_,b,f,book,_,_,_,law⟩ := Conserve.checked gen
  obtain ⟨s,v,y,nf,done,_,own,res,red,last,k,stable⟩ := Live.checked gen
  have same : normal x = nf := M1.Total.agrees (strong x) (by rw [x.property.2.2]; exact stable k (Nat.le_refl _))
  refine ⟨rfl,⟨hist,b,f,book,by rw [eq]; exact law⟩,s,v,y,own,Conserve.scopedOf own res,
    by rw [eq]; exact res,by rw [x.property.2.2]; exact red,by rw [same]; exact last,?_,?_⟩
  · unfold run; rw [eq]; exact done
  · unfold compute; rw [same,x.property.2.2]; exact ⟨k,stable⟩

-- Any two successful fuel choices agree through the same readback.
theorem success (x : Input d t a) {m n s v nf}
    (cpu : compute x m = .ok nf) (machine : run x n = some (s,v)) :
    OwnedStore s ∧ Conserve.Scoped s v ∧ ∃ y,
      Live.ResultOf d.fams.sig (program x) s v y ∧ Star x.val y ∧ Star y nf := by
  obtain ⟨_,_,_,_,y,own,scope,res,red,last,⟨k,done⟩,_⟩ := serial x
  have eq := Pop.stable machine k
  unfold run at done
  rw [done (n+k) (by omega)] at eq
  cases eq
  have norm : normal x = nf := M1.Total.agrees (strong x) cpu
  exact ⟨own,scope,y,res,red,norm ▸ last⟩

open Weave Schedule
theorem parallel (x : Input d t a) (depth : Nat) :
    let ps := programs x depth
    ∃ js f, Weave.Plan d.fams [x.val] js f ∧ ps = js.map DerivationIR.leaf ∧
      ∃ len out, ∃ ys : Fin js.length → Expr,
        let cut := Live.retire d.fams.sig
        let jobs := fun i : Fin js.length => code ps i.val
        (∃ w : List (Event len), Linear w) ∧ Guarantee cut jobs len out ∧
        (∀ u v : List (Event len), Linear (u ++ v) → Placed (play cut jobs u)) ∧
        (∀ i : Fin js.length, Weave.Represents d.fams.sig js[i] (out i) (ys i)) ∧
        ∃ y, f (List.ofFn ys) = [y] ∧ Star x.val y ∧ Star y (normal x) := by
  obtain ⟨u,tr,_,p,_,eq⟩ := paid x
  have root : Weave.Ready d.fams ⟨linear,x.val,some tr,u⟩ := ⟨⟨rfl,p⟩,(facts x).1⟩
  obtain ⟨js,f,q,h⟩ := DerivationIR.sound depth _ root tr rfl
  have same := (eq depth).trans h
  obtain ⟨len,out,ys,g,rep⟩ := Weave.lanes d.log.tabled (fun i : Fin js.length => js[i])
    (fun i => q.1 _ (List.getElem_mem _))
  have gg : Guarantee _ (Weave.programs d.log.tabled q) len out := g
  rw [lanes_eq d.log.tabled q same] at gg
  refine ⟨js,f,q,same,len,out,ys,⟨_,existsLinear len⟩,gg,?_,rep,?_⟩
  · intro a b lin
    apply placed
    intro i
    obtain ⟨s,hit,healthy,_⟩ := (gg _ lin).2 a b rfl i
    exact ⟨s,hit,healthy⟩
  · have steps := Weave.family (a := fun i : Fin js.length => js[i].term) (b := ys) (by
      intro i
      obtain ⟨_,_,_,_,_,_,_,_,_,_,red,_⟩ := rep i
      exact red)
    have r : Compute.Stars (js.map Job.term) (List.ofFn ys) := by
      rw [← congrArg (List.map Job.term) (List.ofFn_getElem (xs := js)),List.map_ofFn]
      exact steps
    have back := q.2 _ r
    generalize hf : f (List.ofFn ys) = zs at back ⊢
    cases back with
    | cons step tail =>
      cases tail
      have nf := M1.Total.reaches (strong x)
      exact ⟨_,rfl,step,Surface.Machine.meets step nf.1 nf.2⟩

-- Index the actual launcher by emitted width, without a runtime Job list.
theorem execute (x : Input d t a) (depth : Nat) :
    let ps := programs x depth
    SafePool d.fams.sig ps ps.length := by
  obtain ⟨js,_,_,eq,len,out,_,possible,g,located,_⟩ := parallel x depth
  have h : SafePool d.fams.sig (programs x depth) js.length :=
    ⟨len,out,possible,fun u v ord => ⟨(g _ ord).1,located u v ord⟩⟩
  have size : (programs x depth).length = js.length := by rw [eq,List.length_map]
  rw [← size] at h
  exact h

-- Open derivations. The masks are the ordinary emitter's capture masks.
open Arena.Conserve Arena.Partition
variable {g : Ctx} {u v : Uses}

theorem mask (tab : Tabled D) (ctx : Param.Formed D.sig g)
    (j : Has D.sig g t) (sp : Spends (flat D.sig) g t u) :
    Mask u (Direct.emit (Generate.ready tab) ctx t j).val.uses := by
  obtain ⟨tr,p⟩ := erasePaid (by simp [flat,tab.table.2.closed]) sp
  have h := (Direct.emit (Generate.ready tab) ctx t j).property
    (fun _ _ k => ⟨_,k,.refl _⟩) p.tree.lower
  rw [← h,Tree.use]
  exact p.tracks

theorem partition {b σ r} {f : Nat → List Nat} (L : Owner.Tickets)
    (tab : Tabled D) (ctx : Param.Formed D.sig g)
    (j : Has D.sig g t) (k : Has D.sig g e)
    (l : Spends (flat D.sig) g t u) (h : Spends (flat D.sig) g e v)
    (stock : Stock D.sig b g σ r (plus u v) (fun i =>
      (Direct.emit (Generate.ready tab) ctx t j).val.uses i ||
      (Direct.emit (Generate.ready tab) ctx e k).val.uses i))
    (nd : (rights f r).Nodup) :
    let a := (Direct.emit (Generate.ready tab) ctx t j).val.uses
    let z := (Direct.emit (Generate.ready tab) ctx e k).val.uses
    let total := pick L (due f (plus u v) r)
    let left := pick L (due f u r)
    let right := pick L (due f v r)
    (∀ i, a i = true → z i = true → ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) ∧
    Research.Ownership.Join total (pick L (rights f (burn z (burn a r)))) (pick L (rights f r)) ∧
    Research.Ownership.Join left right total ∧ Research.Ownership.Join right left total := by
  have lm := mask tab ctx j l
  have rm := mask tab ctx k h
  obtain ⟨both,perm⟩ := Conserve.siblings lm rm stock
  have uniq := (List.nodup_append.mp ((Conserve.budget f (plus u v) r).nodup_iff.mpr nd)).1
  have parts := Partition.split (L := L) uniq (perm f)
  exact ⟨both,(Partition.context lm rm stock nd).1,parts,parts.comm⟩

-- Same result type, usage, and *direct* program. Kernel answers differ.
-- The logical source indices cannot be recovered after erasure.
open Projection.Limits in
theorem cannotForget (tab : Tabled D) :
    ¬ ∃ f : Program → Expr → Uses → Expr, ∀ z a u nf (ty : Types D.sig [] z a),
      Shown D [] z → Spends (flat D.sig) [] z u → computeAt 8 z = .ok nf →
      f (single tab z ⟨a,ty⟩) a u = nf := by
  rintro ⟨f,h⟩
  have eq (k) : f Frag.imm.program (.univ 1) zero = piTy k := by
    obtain ⟨ty,sh,sp,_,cpu⟩ := forgotten D k
    have hit := h _ _ _ _ ty sh sp cpu
    rw [single_eq tab ⟨_,ty⟩ (show Paid (flat D.sig) [] (piTy k) .imm zero from .imm .pi)] at hit
    exact hit
  cases (eq .once).symm.trans (eq .many)

#print axioms cannotForget
#print axioms success
#print axioms accepts
#print axioms serial
#print axioms parallel
#print axioms execute
#print axioms partition
end RulesOnly
