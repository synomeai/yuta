import Yuta.Kernel.TypingSubstitution

/-! Reduction keeps the type of a term, also for families with parameters. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-! ## Unused binders stay unused -/

def shiftAt (d : Nat) : Expr → Expr := mapVars (fun d i => .var (i+1+d)) d

theorem shiftAt_run (d : Nat) (t : Expr) : shiftAt d t = run (raises (fun i => .var (i+1)) d) t := by
  rw [runUnder]; unfold shiftAt; congr 1
  funext d i; simp [atDepth,lift,mapVars]

section
variable (d : Nat)
@[simp] theorem shiftGlobal (k) : shiftAt d (.global k) = .global k := by simp [shiftAt,mapVars]
@[simp] theorem shiftUniv (l) : shiftAt d (.univ l) = .univ l := by simp [shiftAt,mapVars]
@[simp] theorem shiftPi (k b a t) : shiftAt d (.pi k b a t) = .pi k b (shiftAt d a) (shiftAt (d+1) t) := by simp [shiftAt,mapVars]
@[simp] theorem shiftSigma (k b a t) : shiftAt d (.sigma k b a t) = .sigma k b (shiftAt d a) (shiftAt (d+1) t) := by simp [shiftAt,mapVars]
@[simp] theorem shiftLam (k b a t) : shiftAt d (.lam k b a t) = .lam k b (shiftAt d a) (shiftAt (d+1) t) := by simp [shiftAt,mapVars]
@[simp] theorem shiftApp (f x) : shiftAt d (.app f x) = .app (shiftAt d f) (shiftAt d x) := by simp [shiftAt,mapVars]
@[simp] theorem shiftPack (s x y) : shiftAt d (.pack s x y) = .pack (shiftAt d s) (shiftAt d x) (shiftAt d y) := by simp [shiftAt,mapVars]
@[simp] theorem shiftSplit (x m t) : shiftAt d (.split x m t) = .split (shiftAt d x) (shiftAt (d+1) m) (shiftAt (d+2) t) := by simp [shiftAt,mapVars]
@[simp] theorem shiftFam (k xs) : shiftAt d (.fam k xs) = .fam k (xs.map (shiftAt d)) := by simp [shiftAt,mapVars]
@[simp] theorem shiftIntro (k j xs) : shiftAt d (.intro k j xs) = .intro k j (xs.map (shiftAt d)) := by simp [shiftAt,mapVars]
@[simp] theorem shiftElim (k p m bs x) : shiftAt d (.elim k p m bs x) = .elim k p (shiftAt d m) (bs.map (shiftAt d)) (shiftAt d x) := by simp [shiftAt,mapVars]
theorem shiftVar (i) : ∃ j, shiftAt d (.var i) = .var j := by simp only [shiftAt,mapVars]; split <;> exact ⟨_,rfl⟩
end

theorem parShift {t : Expr} : ∀ {d u}, Par (shiftAt d t) u → ∃ v, u = shiftAt d v ∧ Par t v := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ {d ys}, Pars (xs.map (shiftAt d)) ys → ∃ zs, ys = zs.map (shiftAt d) ∧ Pars xs zs) with
  | var i => intro d u h; obtain ⟨j,e⟩ := shiftVar d i; rw [e] at h; cases h; exact ⟨.var i,e.symm,.var⟩
  | global k => intro d u h; simp only [shiftGlobal] at h; cases h; exact ⟨.global k,by simp,.global⟩
  | univ l => intro d u h; simp only [shiftUniv] at h; cases h; exact ⟨.univ l,by simp,.univ⟩
  | pi k b a t ia it =>
    intro d u h
    simp only [shiftPi] at h
    cases h with | pi x y => obtain ⟨_,rfl,nx⟩ := ia x; obtain ⟨_,rfl,ny⟩ := it y; exact ⟨_,(shiftPi ..).symm,.pi nx ny⟩
  | sigma k b a t ia it =>
    intro d u h
    simp only [shiftSigma] at h
    cases h with | sigma x y => obtain ⟨_,rfl,nx⟩ := ia x; obtain ⟨_,rfl,ny⟩ := it y; exact ⟨_,(shiftSigma ..).symm,.sigma nx ny⟩
  | lam k b a t ia it =>
    intro d u h
    simp only [shiftLam] at h
    cases h with | lam x y => obtain ⟨_,rfl,nx⟩ := ia x; obtain ⟨_,rfl,ny⟩ := it y; exact ⟨_,(shiftLam ..).symm,.lam nx ny⟩
  | app f x jf jx =>
    intro d u h
    rw [shiftApp] at h
    generalize e : shiftAt d f = f' at h
    cases h with
    | app p q => subst e; obtain ⟨_,rfl,np⟩ := jf p; obtain ⟨_,rfl,nq⟩ := jx q; exact ⟨_,(shiftApp ..).symm,.app np nq⟩
    | @beta t t' _ x' k b a p q =>
      cases f <;> try (first | (obtain ⟨_,z⟩ := shiftVar d _; rw [z] at e; contradiction) | (simp at e; done))
      rename_i k' b' a₀ t₀
      rw [shiftLam] at e; cases e
      obtain ⟨v,ev,pv⟩ := jf (d := d) (Par.lam (k := k) (b := b) (.same (shiftAt d a₀)) p |> (shiftLam .. ▸ ·))
      obtain ⟨_,rfl,nq⟩ := jx q
      cases pv with
      | lam _ r2 =>
        simp only [shiftLam,Expr.lam.injEq] at ev; obtain ⟨-,-,-,rfl⟩ := ev
        refine ⟨_,?_,.beta r2 nq⟩
        simp only [shiftAt_run,runSub]
        rfl
  | pack s x y a b c =>
    intro d u h
    rw [shiftPack] at h
    cases h with
    | pack x y z =>
      obtain ⟨_,rfl,nx⟩ := a x; obtain ⟨_,rfl,ny⟩ := b y; obtain ⟨_,rfl,nz⟩ := c z; exact ⟨_,(shiftPack ..).symm,.pack nx ny nz⟩
  | split x m t a b c =>
    intro d u h
    rw [shiftSplit] at h
    generalize e : shiftAt d x = f' at h
    cases h with
    | split x y z =>
      subst e
      obtain ⟨_,rfl,nx⟩ := a x; obtain ⟨_,rfl,ny⟩ := b y; obtain ⟨_,rfl,nz⟩ := c z; exact ⟨_,(shiftSplit ..).symm,.split nx ny nz⟩
    | @pair _ _ _ _ _ _ S _ p q r =>
      cases x <;> try (first | (obtain ⟨_,z⟩ := shiftVar d _; rw [z] at e; contradiction) | (simp at e; done))
      rename_i s x y
      rw [shiftPack] at e; cases e
      obtain ⟨v,ev,pv⟩ := a (d := d) (Par.pack (.same (shiftAt d s)) q r |> (shiftPack .. ▸ ·))
      obtain ⟨_,rfl,np⟩ := c p
      cases pv with
      | pack _ q2 r2 =>
        simp only [shiftPack,Expr.pack.injEq] at ev; obtain ⟨-,rfl,rfl⟩ := ev
        refine ⟨_,?_,.pair np q2 r2⟩
        simp only [shiftAt_run,runSub]
        rfl
  | fam k xs ih => intro d u h; rw [shiftFam] at h; cases h with | fam p => obtain ⟨_,rfl,np⟩ := ih p; exact ⟨_,(shiftFam ..).symm,.fam np⟩
  | intro k j xs ih => intro d u h; rw [shiftIntro] at h; cases h with | intro p => obtain ⟨_,rfl,np⟩ := ih p; exact ⟨_,(shiftIntro ..).symm,.intro np⟩
  | elim k p m bs x a b c =>
    intro d u h
    rw [shiftElim] at h
    generalize e : shiftAt d x = f' at h
    cases h with
    | elim x y z =>
      subst e
      obtain ⟨_,rfl,nx⟩ := a x; obtain ⟨_,rfl,ny⟩ := b y; obtain ⟨_,rfl,nz⟩ := c z; exact ⟨_,(shiftElim ..).symm,.elim nx ny nz⟩
    | iota hm hb hx arm route len =>
      cases x <;> try (first | (obtain ⟨_,z⟩ := shiftVar d _; rw [z] at e; contradiction) | (simp at e; done))
      rename_i k' j' ys
      rw [shiftIntro] at e; cases e
      obtain ⟨v,ev,pv⟩ := c (d := d) (Par.intro hx |> (shiftIntro .. ▸ ·))
      obtain ⟨_,rfl,nhm⟩ := a hm
      obtain ⟨cs,rfl,nhb⟩ := b hb
      cases pv with
      | intro hx2 =>
        simp only [shiftIntro,Expr.intro.injEq,true_and] at ev; subst ev
        rw [List.getElem?_map,Option.map_eq_some_iff] at arm
        obtain ⟨c',ec,rfl⟩ := arm
        refine ⟨_,?_,.iota nhm nhb hx2 ec route (by simpa using len)⟩
        have f : shiftAt d = run (raises (fun i => .var (i+1)) d) := funext (shiftAt_run d)
        rw [f,runApps,runInputs]
  | nil => cases ‹Pars _ _›; exact ⟨[],rfl,.nil⟩
  | cons x xs a b =>
    rename_i d ys h
    cases h with
    | cons p q => obtain ⟨_,rfl,np⟩ := a p; obtain ⟨_,rfl,nq⟩ := b q; exact ⟨_::_,rfl,.cons np nq⟩

theorem parLift {t u} (h : Par (lift 1 t) u) : ∃ v, u = lift 1 v ∧ Par t v := parShift (d := 0) h

theorem Idle.par {n t u} (h : Idle n t) (p : Par t u) : Idle n u := by
  induction h generalizing u with
  | zero => exact .zero
  | succ _ ih => cases p with | lam _ b => obtain ⟨_,rfl,q⟩ := parLift b; exact .succ (ih q)

/-! ## Changing types inside a derivation -/
section
variable {d : Sig} {g : Ctx}


theorem changeDomain (sig : Tidy d) {m a b t u} (p : Join a b) (j : Types d (⟨m,a⟩::g) t u) : Types d (⟨m,b⟩::g) t u := by
  exact (Retypes.refl.cons p).typed sig j

theorem applyOne (sig : Tidy d) {m a t u x} (j : Types d (⟨m,a⟩::g) t u) (h : Types d g x a) :
    Types d g (Yuta.Term.subst [x] t) (Yuta.Term.subst [x] u) := by
  rw [← runPlug]
  exact substitution sig j (Maps.single h)

theorem applyTwo (sig : Tidy d) {m n a b t u x y} (j : Types d (⟨n,b⟩::⟨m,a⟩::g) t u)
    (h : Types d g x a) (k : Types d g y (Yuta.Term.subst [x] b)) : Types d g (Yuta.Term.subst [y,x] t) (Yuta.Term.subst [y,x] u) := by
  rw [← runPlug]
  rw [← plugSnoc]
  exact substitution sig j ((Maps.single (b := ⟨m,a⟩) h).snoc (by simpa only [runPlug] using k))

theorem applyList {seen bs xs} (ok : Insts d g seen bs xs) (a : Expr) {f}
    (fn : Types d g f (Yuta.Term.subst seen (arrows bs a))) : Types d g (apps f xs) (Yuta.Term.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs f with
  | nil => cases ok; exact fn
  | cons b bs ih =>
    cases ok with
    | @cons _ x _ _ _ _ _ head tail =>
      rw [← runPlug,show arrows (b::bs) a = .pi .once b.mode b.ty (arrows bs a) from rfl,runPi,runPlug] at fn
      have next := Yuta.Typing.Derivation.app (conversion := true) fn (.refl _) (x := x) (.cons (by simpa using head) .nil)
      rw [openOne] at next
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail next

theorem Insts.move {seen past bs xs} (ok : Insts d g seen bs xs) (h : Meet seen past) : Insts d g past bs xs := by
  induction bs generalizing seen past xs with
  | nil => cases ok; exact .nil
  | cons b bs ih => cases ok with | cons a r => exact .cons (a.conv (h.inst _)) (ih r (.cons (.refl _) h))

theorem Insts.append {seen bs xs cs ys} (a : Insts d g seen bs xs) (b : Insts d g (xs.reverse ++ seen) cs ys) :
    Insts d g seen (bs ++ cs) (xs ++ ys) := by
  induction bs generalizing seen xs with
  | nil => cases a; exact b
  | cons _ _ ih => cases a with | cons first tail => exact .cons first (ih tail (by simpa [List.reverse_cons] using b))

theorem Insts.split {seen bs cs xs} (h : Insts d g seen (bs ++ cs) xs) :
    Insts d g seen bs (xs.take bs.length) ∧ Insts d g ((xs.take bs.length).reverse ++ seen) cs (xs.drop bs.length) := by
  induction bs generalizing seen xs with
  | nil => exact ⟨.nil,h⟩
  | cons b bs ih =>
    cases h with
    | cons a r =>
      obtain ⟨u,v⟩ := ih r
      refine ⟨.cons a u,?_⟩
      simpa using v

/-- Forget the restriction on the last step. All premises are unchanged. -/
theorem Origin.types {d g t a} (o : Origin d g t a) : Types d g t a := by
  cases o <;> constructor <;> assumption

/-- Strip exactly the trailing conversions, retaining every premise. -/
theorem Types.origin {d g t a} (h : Types d g t a) : ∃ b, Origin d g t b ∧ Join b a := by
  induction h using Types.induct (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | conv _ v ih => obtain ⟨_,l,r⟩ := ih; exact ⟨_,l,r.trans v⟩
  | _ => first | trivial | exact ⟨_,by constructor <;> assumption,.refl _⟩

theorem types_iff_origin {d g t a} :
    Types d g t a ↔ ∃ b, Origin d g t b ∧ Join b a :=
  ⟨Types.origin, fun ⟨_,o,j⟩ => o.types.conv j⟩

/-- What a value's form says about its type. -/
def Form (d : Sig) (g : Ctx) (T : Expr) : Expr → Prop
  | .lam k m A e => ∃ B, Types d (⟨m,A⟩::g) e B ∧ Join (.pi k m A B) T
  | .pack S x y => ∃ m n A B, Join S (.sigma m n A B) ∧ Insts d g [] [⟨m,A⟩,⟨n,B⟩] [x,y] ∧ Join S T
  | .intro key j xs => ∃ f row, d.find key = some f ∧ f.shape.rows[j]? = some row ∧
      Insts d g [] (row.fields.map (Field.binding key)) xs ∧ Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) T
  | _ => True

theorem Types.form {t a} (j : Types d g t a) : Form d g a t := by
  obtain ⟨_,o,eq⟩ := j.origin
  cases o with
  | lam _ h => exact ⟨_,h,eq⟩
  | pack _ h l => exact ⟨_,_,_,_,h,l,eq⟩
  | intro f r h => exact ⟨_,_,f,r,h,eq⟩
  | _ => trivial

theorem betaType (sig : Tidy d) {k b A t x U l c C B} (f : Types d g (.lam k b A t) U) (v : Join U (.pi l c C B))
    (args : Insts d g [] [⟨c,C⟩] [x]) : Types d g (Yuta.Term.subst [x] t) (Yuta.Term.subst [x] B) := by
  obtain ⟨_,body,p⟩ := f.form
  obtain ⟨rfl,rfl,e,r⟩ := (p.trans v).pi
  cases args with
  | cons a _ =>
    rw [runEmpty,id_eq] at a
    exact (applyOne sig body (a.conv e.symm)).conv (r.plugBoth _)

theorem pairType (sig : Tidy d) {S x y U b c A B t m} (f : Types d g (.pack S x y) U) (v : Join U (.sigma b c A B))
    (body : Types d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair U m)) : Types d g (Yuta.Term.subst [y,x] t) (Yuta.Term.subst [.pack S x y] m) := by
  obtain ⟨_,_,_,_,z,args,p⟩ := f.form
  obtain ⟨rfl,rfl,e,r⟩ := (z.symm.trans (p.trans v)).sigma
  cases args with
  | cons a l =>
    cases l with
    | cons h _ =>
      rw [runEmpty,id_eq] at a
      have j := applyTwo sig body (a.conv e) (h.conv (r.plugBoth _))
      rw [unpack_expose] at j
      obtain ⟨_,l,r⟩ := p
      have aux : ∀ {s w}, Par s w → Par (Yuta.Term.subst [.pack s x y] m) (Yuta.Term.subst [.pack w x y] m) :=
        fun h => (Par.same _).inst (.cons (.pack h (.same _) (.same _)) .nil)
      exact j.conv ⟨_,r.map (fun s => Yuta.Term.subst [.pack s x y] m) aux,l.map (fun s => Yuta.Term.subst [.pack s x y] m) aux⟩

/-- A function that is handed parameters equal to `ps`. -/
theorem applyGiven {k} : ∀ {Ps ps : List Expr} {seen past ys f a}, Types d g f (given k seen Ps ps a) →
    Insts d g past (Ps.map Binder.index) ys → Meet seen past → Meet ps ys → Types d g (apps f ys) a
  | [],_,_,_,_,_,_,h,i,_,_ => by cases i; simpa [given,apps] using h
  | P::Ps,_,_,_,_,_,_,h,.cons x r,m,.cons z zs => by
    rw [given] at h
    have one := Yuta.Typing.Derivation.app (conversion := true) h (.refl _) (.cons (by simpa using x.conv (m.inst P).symm) .nil)
    rw [dropOne] at one
    have done := applyGiven one r (.cons z m) zs
    exact done

theorem givenJoin {k a b} (h : Join a b) : ∀ (seen Ps ps : List Expr), Join (given k seen Ps ps a) (given k seen Ps ps b)
  | _,[],_ => by simpa [given] using h
  | _,_::_,[] => by simpa [given] using h
  | seen,P::Ps,p::ps => by
    simp only [given]
    exact (givenJoin h (p::seen) Ps ps).map (fun t => .pi k .index (Yuta.Term.subst seen P) (lift 1 t)) fun p => .pi (.same _) (p.shifted 1)

/-! ## What `elim` does to a constructor -/

theorem selected {n Ps key ps m} {cs : Cases} (ok : Arms d g n Ps key ps m cs) {row j bits arm} (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope n key ps row bits m = .ok s ∧ Types d g arm (given .once [] Ps ps (s.expected key j row m)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch scope _ term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact ⟨_,scope,term⟩
      · exact ih rest tail

theorem Meet.size {xs ys} (h : Meet xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

structure Elimination (d : Sig) (g : Ctx) (key : String) (p : Routes) (m : Expr) (bs : List Expr) (f : Decl) (ps : List Expr) : Prop where
  found : d.find key = some f
  routes : p.length = f.shape.rows.length
  arms : bs.length = f.shape.rows.length
  size : ps.length = f.params
  bare : Idle f.params m
  motive : ∃ l, Types d g m (given .many [] (f.shape.indices.take f.params) ps (Yuta.Term.subst ps.reverse (motiveTy key f l)))
  methods : Arms d g f.params (f.shape.indices.take f.params) key ps m (f.shape.rows.zipIdx.zip (p.zip bs))

theorem Types.elimination {key p m bs x a} (j : Types d g (.elim key p m bs x) a) :
    ∃ f ty ix, Elimination d g key p m bs f (ix.take f.params) ∧ Types d g x ty ∧ Join ty (.fam key ix) := by
  obtain ⟨_,o,_⟩ := j.origin
  cases o with
  | elim f r l j v len i mt ms => exact ⟨_,_,_,⟨f,r,l,len,i,⟨_,mt⟩,ms⟩,j,v⟩

theorem Elimination.at {key p m bs f ps ix x ty} (E : Elimination d g key p m bs f ps) (j : Types d g x ty)
    (v : Join ty (.fam key ix)) (h : ix.take f.params = ps) : Types d g (.elim key p m bs x) (apps m (ix ++ [x])) := by
  subst h
  obtain ⟨_,mt⟩ := E.motive
  exact .elim E.found E.routes E.arms j v E.size E.bare mt E.methods

variable {s : Branch} {seen actual : List Expr}

/-- A direct child has the parameters `ps`. -/
theorem paramSeen {n : Nat} {ps own : List Expr} (h : ps.length = n) :
    (paramVars n own.length).map (Yuta.Term.subst (own ++ ps.reverse)) = ps := by
  have := paramValues (n := n) (xs := ps ++ own.reverse) (by simp; omega)
  simpa [← h] using this

theorem argumentsGrow {key p m bs f ps} (E : Elimination d g key p m bs f ps) {fs bits xs out} {own : List Expr}
    (scope : Yuta.Term.grow key m s fs bits = .ok out) (closed : LocalFields key (own ++ ps.reverse).length fs)
    (keep : uniformFields f.params own.length fs = true)
    (args : Insts d g (own ++ ps.reverse) (fs.map (Field.binding key)) xs) (pre : BranchPrefix (Insts d g) s (own ++ ps.reverse) actual) :
    BranchPrefix (Insts d g) out (xs.reverse ++ (own ++ ps.reverse)) ((inputs key p m bs xs bits).reverse ++ actual) := by
  induction fs generalizing s own actual bits xs with
  | nil =>
    cases args
    cases bits with
    | nil => rw [Yuta.Term.grow] at scope; cases scope; exact pre
    | cons => simp [Yuta.Term.grow,throw] at scope
  | cons field fs ih =>
    rw [LocalFields] at closed
    cases args with
    | @cons _ x _ _ _ _ _ head tail =>
      have a := pre.arg (b := field.binding key) closed.1
      have rest : uniformFields f.params (x::own).length fs = true := by
        cases field with
        | stored => simpa [uniformFields] using keep
        | child => simp only [uniformFields,Bool.and_eq_true] at keep; exact keep.2
      cases bits with
      | nil => simp [Yuta.Term.grow,throw] at scope
      | cons down rs =>
        cases down with
        | false =>
          rw [Yuta.Term.grow] at scope
          have next := pre.more Insts.append (added := [s.arg (field.binding key)]) (extra := [x]) x []
            rfl (by simp [Yuta.Term.subst,mapVars,lift_zero]) (.cons (a.symm ▸ head) .nil)
          simpa [inputs,List.append_assoc] using ih (own := x::own) scope closed.2 rest tail next
        | true =>
          cases field with
          | stored => rw [Yuta.Term.grow] at scope; contradiction
          | child b ix =>
            rw [Yuta.Term.grow] at scope
            let y := Expr.elim key p m bs x
            have child : Types d g x (.fam key (ix.map (Yuta.Term.subst (own ++ ps.reverse)))) := by
              simp only [Field.binding,Yuta.Term.subst,mapVars] at head
              exact head
            have hyp : Types d g y (Yuta.Term.subst (x::actual) (s.ih m ix)) := by
              rw [pre.ihType (key := key) m x ix closed.1]
              refine E.at child (.refl _) ?_
              simp only [uniformFields,Bool.and_eq_true,beq_iff_eq] at keep
              rw [← List.map_take,keep.1,paramSeen E.size]
            have first : Types d g x (Yuta.Term.subst actual (s.arg ⟨b,.fam key ix⟩).ty) := a.symm ▸ head
            have next := pre.more Insts.append (added := (s.arg ⟨b,.fam key ix⟩).descend (s.ih m ix))
              (extra := [y,x]) x [b] rfl (by simp [Yuta.Term.subst,mapVars,lift_zero]) (.cons first (.cons hyp .nil))
            simpa [inputs,List.append_assoc,y] using ih (own := x::own) scope closed.2 rest tail next

theorem localDrop {key : String} {fs : List Field} {n k : Nat} (h : LocalFields key k fs) (le : n ≤ fs.length) :
    LocalFields key (k+n) (fs.drop n) := by
  induction n generalizing fs k with
  | zero => exact h
  | succ n ih => cases fs with
    | nil => simp at le
    | cons f fs => have := ih h.2 (by simpa using le); rwa [show k+1+n = k+(n+1) by omega] at this

/-- A constructor meets its branch: the branch takes the parameters again and
then what `inputs` hands over. -/
theorem armParts (sig : Tidy d) {key p m bs f ps j xs ty ix arm bits} (E : Elimination d g key p m bs f ps)
    (subj : Types d g (.intro key j xs) ty) (v : Join ty (.fam key ix)) (h : ix.take f.params = ps)
    (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    ∃ row s, f.shape.rows[j]? = some row ∧ branchScope f.params key ps row bits m = .ok s ∧
      Types d g arm (given .once [] (f.shape.indices.take f.params) ps (s.expected key j row m)) ∧
      f.params ≤ xs.length ∧ xs.length = row.fields.length ∧ Meet (row.result.map (Yuta.Term.subst xs.reverse)) ix ∧ Meet (xs.take f.params) ps ∧
      Insts d g [] ((f.shape.indices.take f.params).map Binder.index) (xs.take f.params) ∧
      BranchPrefix (Insts d g) s ((xs.drop f.params).reverse ++ ps.reverse) (inputs key p m bs (xs.drop f.params) (bits.drop f.params)).reverse := by
  obtain ⟨_,row,found,tag,args,lands⟩ := subj.form
  rw [E.found] at found; cases found
  have lands := lands.trans v
  have mem := List.mem_of_getElem? tag
  have z : f.shape.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨s,scope,body⟩ := selected E.methods (List.mem_of_getElem? (zipAt z (zipAt r a)))
  obtain ⟨tele,closed,le⟩ := sig.neat E.found mem
  have un := (sig.fams _ _ E.found).1
  have kept := uniformRow un mem
  have size := instLength args
  rw [List.length_map] at size
  obtain ⟨b1,_,grow⟩ := scopeOK scope
  have near : Meet (xs.take f.params) ps := by
    have := (Meet.of lands).2.take f.params
    rw [h,← List.map_take,kept.result,← size,paramValues (by omega)] at this
    exact this
  -- The parameters come first and are given back unused.
  rw [← List.take_append_drop f.params row.fields,List.map_append] at args
  obtain ⟨front,back⟩ := args.split
  have lt : ((row.fields.take f.params).map (Field.binding key)).length = f.params := by simp; omega
  rw [lt] at front back
  have names : (row.fields.take f.params).map (Field.binding key) = (f.shape.indices.take f.params).map Binder.index := by
    rw [kept.fields,List.map_map]; rfl
  rw [names] at front
  rw [List.append_nil] at back
  have back := back.move near.reverse
  have pre : BranchPrefix (Insts d g) {originals := ps.reverse} ([] ++ ps.reverse) [] :=
    ⟨rfl,by simp only [runEmpty,List.map_id,List.nil_append],.nil⟩
  have loc := localDrop (n := f.params) (fieldsLocal tele) le
  have reach := argumentsGrow E (own := []) grow (by simpa [E.size] using loc) kept.children back pre
  refine ⟨row,s,tag,scope,body,by omega,by omega,(Meet.of lands).2,near,front,?_⟩
  simpa using reach

theorem armType (sig : Tidy d) {key p m bs f ps j xs ty ix arm bits} (E : Elimination d g key p m bs f ps)
    (subj : Types d g (.intro key j xs) ty) (v : Join ty (.fam key ix)) (h : ix.take f.params = ps)
    (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    Types d g (apps arm (inputs key p m bs xs bits)) (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨row,s,tag,scope,body,le,size,lands,near,front,reach⟩ := armParts sig E subj v h a r
  obtain ⟨_,closed,_⟩ := sig.neat E.found (List.mem_of_getElem? tag)
  obtain ⟨b1,_,_⟩ := scopeOK scope
  have fn := applyGiven body front .nil near.symm
  have ar := reach.typed
  rw [List.reverse_reverse] at ar
  have typed := applyList ar (s.goal key j row m) (f := apps arm (xs.take f.params)) (by
    rw [runEmpty,id_eq]
    simpa [arrows,Branch.expected,List.foldr_reverse] using fn)
  rw [inputsSkip key p m arm bs (by omega) b1,List.append_nil] at typed
  rw [resultType s key j row m (ps ++ xs.drop f.params) _ (by simp [E.size]; omega) (by simpa using reach.width)
    (by simpa using reach.recover) fun t ht => scopedAt (List.all_eq_true.mp closed t ht)] at typed
  have near' : Meet xs (ps ++ xs.drop f.params) := by
    have := near.append (.refl (xs.drop f.params))
    rwa [List.take_append_drop] at this
  refine typed.conv (Meet.apps ?_ m).symm
  exact ((lands.symm.trans (near'.reverse.insts row.result)).append (.cons (near'.map (Expr.intro key j) fun p => .intro p) .nil))
end

/-! ## The type of a branch follows the motive and the parameters -/

theorem growAny {key m s fs bits t} (h : Yuta.Term.grow key m s fs bits = .ok t) (w : Expr) (r : Branch) :
    ∃ u, Yuta.Term.grow key w r fs bits = .ok u := by
  induction fs generalizing bits s r with
  | nil => cases bits with
    | nil => exact ⟨_,by rw [Yuta.Term.grow]⟩
    | cons => simp [Yuta.Term.grow,throw] at h
  | cons f fs ih => cases bits with
    | nil => simp [Yuta.Term.grow,throw] at h
    | cons z zs => cases z with
      | false => rw [Yuta.Term.grow] at h ⊢; exact ih h _
      | true => cases f with
        | stored => rw [Yuta.Term.grow] at h; contradiction
        | child => rw [Yuta.Term.grow] at h ⊢; exact ih h _

theorem scopeMeet {n key ps qs row bits m m' s} (neat : Neat key n row) (len : ps.length = n)
    (h : branchScope n key ps row bits m = .ok s) (p : Join m m') (q : Meet ps qs) (j : Nat) :
    ∃ r, branchScope n key qs row bits m' = .ok r ∧ Join (s.expected key j row m) (r.expected key j row m') := by
  obtain ⟨tele,closed,le⟩ := neat
  let vs := (List.range n).map fun i => Expr.var (i+1)
  have back : ∀ (m : Expr) (us : List Expr), us.length = n → vs.map (run (plug (m::us))) = us := by
    intro m us l
    apply List.ext_getElem?
    intro i
    simp only [vs,List.getElem?_map]
    by_cases k : i < n
    · rw [List.getElem?_range k]
      simp [runVar,plug,List.getElem?_eq_getElem (show i < us.length by omega)]
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]; rfl
  have size : qs.length = n := q.size.symm.trans len
  obtain ⟨x,y,z⟩ := scopeOK h
  obtain ⟨_,z⟩ := growAny z (.var 0) {originals := vs.reverse}
  have generic := scopeOf x y z
  obtain ⟨v,a,b⟩ := scopeRun tele closed (by simp [vs]) le generic (plug (m::ps)) j
  obtain ⟨r,c,e⟩ := scopeRun tele closed (by simp [vs]) le generic (plug (m'::qs)) j
  rw [back _ _ len,show run (plug (m::ps)) (.var 0) = m by simp [plug]] at a
  rw [back _ _ size,show run (plug (m'::qs)) (.var 0) = m' by simp [plug]] at c
  rw [show run (plug (m::ps)) (.var 0) = m by simp [plug]] at b
  rw [show run (plug (m'::qs)) (.var 0) = m' by simp [plug]] at e
  rw [h] at a; cases a
  refine ⟨r,c,?_⟩
  rw [← b,← e,runPlug,runPlug]
  exact Meet.inst (.cons p q) _

/-! ## The theorem -/
section
variable {d : Sig}

theorem parallelType (sig : Tidy d) {g t a} (j : Types d g t a) {u} (p : Par t u) : Types d g u a := by
  induction j using Types.induct
    (motive_2 := fun g seen bs xs _ => ∀ {ys past}, Pars xs ys → Meet seen past → Insts d g past bs ys)
    (motive_3 := fun g n Ps key ps m cs _ => ∀ {m' ds}, Par m m' → CasePar cs ds → ps.length = n →
      (∀ z ∈ cs, Neat key n z.1.1) → Arms d g n Ps key ps m' ds) generalizing u with
  | var e => cases p; exact .var e
  | global e => cases p; exact .global e
  | univ => cases p; exact .univ
  | conv _ eq ih => exact .conv (ih p) eq
  | pi _ _ l r => cases p with | pi a b => exact .pi (l a) (changeDomain sig a.join (r b))
  | sigma _ _ l r => cases p with | sigma a b => exact .sigma (l a) (changeDomain sig a.join (r b))
  | lam _ _ l r =>
    cases p with
    | lam a b =>
      apply Derivation.conv (.lam (l a) (changeDomain sig a.join (r b)))
      exact (Par.pi a (.same _)).join.symm
  | app _ v _ l r =>
    cases p with
    | app f x =>
      apply Derivation.conv (.app (l f) v (r (.cons x .nil) .nil))
      exact ((Par.same _).inst (.cons x .nil)).join.symm
    | beta t x =>
      apply Derivation.conv (betaType sig (l (.lam (.same _) t)) v (r (.cons x .nil) .nil))
      exact ((Par.same _).inst (.cons x .nil)).join.symm
  | pack _ v _ l r =>
    cases p with
    | pack s x y =>
      exact (Yuta.Typing.Derivation.pack (l s) (s.join.symm.trans v) (r (.cons x (.cons y .nil)) .nil)).conv s.join.symm
  | split _ v _ _ l r w =>
    cases p with
    | split x y z =>
      apply Derivation.conv (.split (l x) v (r y) ((w z).conv (y.exposed _).join))
      exact (y.inst (.cons x .nil)).join.symm
    | pair t x y =>
      apply Derivation.conv (pairType sig (l (.pack (.same _) x y)) v (w t))
      exact ((Par.same _).inst (.cons (.pack (.same _) x y) .nil)).join.symm
  | fam f _ ih => cases p with | fam xs => exact .fam f (ih xs .nil)
  | intro f tag _ ih =>
    cases p with
    | intro xs =>
      apply Derivation.conv (.intro f tag (ih xs .nil))
      exact ((Pars.meet xs).reverse.insts _).symm.fam _
  | elim f routes arms _ v len i _ _ hx hm hs =>
    have neat := neatZip (fun _ => sig.neat f)
    cases p with
    | elim a b x =>
      apply Derivation.conv (.elim f routes (b.size.symm.trans arms) (hx x) v len (i.par a) (hm a) (hs a (zipPar b _ _) len (neat _ _)))
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact (Par.app (a.spine (.same _)) x).join.symm
    | iota a b xs arm path _ =>
      apply Derivation.conv (armType sig ⟨f,routes,b.size.symm.trans arms,len,i.par a,⟨_,hm a⟩,hs a (zipPar b _ _) len (neat _ _)⟩
        (hx (.intro xs)) v rfl arm path)
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact (Par.app (a.spine (.same _)) (.intro xs)).join.symm
  | nil => rename_i _ _ h _; cases h; exact .nil
  | cons _ _ l r =>
    rename_i _ _ h k
    cases h with
    | cons a b => exact .cons ((l a).conv (k.inst _)) (r b (.cons a.join k))
  | empty => rename_i _ _ _ h _ _; cases h; exact .empty
  | branch scope i _ _ hb rest =>
    rename_i _ _ p h len loc
    cases h with
    | cons a b =>
      obtain ⟨_,e,u⟩ := scopeMeet (loc _ (List.mem_cons_self ..)) len scope p.join (.refl _) _
      exact .branch e (i.par a) ((hb a).conv (givenJoin u ..)) (rest p b len (fun x hx => loc x (List.mem_cons_of_mem _ hx)))

theorem multiType (sig : Tidy d) {g t a u} (j : Types d g t a) (p : Star t u) : Types d g u a := by
  induction p with
  | refl => exact j
  | cons l _ ih => exact ih (parallelType sig j l)
end

#print axioms multiType
end Yuta.Typing
