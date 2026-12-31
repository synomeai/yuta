import Ports

/-! A consumer of the typed Tree. No pass over Machine instructions.
Only negative guarantees valid under every substitution may trigger release. -/
namespace Arena.PortCut
open Yuta.Memory Yuta.Memory.Model Arena.Flow Arena.Pop Arena.Live
open YutaUsage (Grant Calls)

structure Mask where
  fn : Bool
  zero : Bool
  one : Bool
  two : Bool
  deriving Repr, DecidableEq

-- true means that sharing has not been ruled out.
structure Info extends Mask where
  result : Bool
  deriving Repr, DecidableEq

def join (l r : Mask) : Mask := ⟨l.fn || r.fn,l.zero || r.zero,l.one || r.one,l.two || r.two⟩
def empty : Mask := ⟨false,false,false,false⟩

def Mask.pair (u : Mask) : Nat → Bool
  | 0 => u.zero
  | 1 => u.one
  | _ => u.two

def atWidth (n : Nat) (b : Bool) : Mask :=
  ⟨false,n == 0 && b,n == 1 && b,decide (2 ≤ n) && b⟩
theorem atWidth_self (n : Nat) (b) : (atWidth n b).pair n = b := by
  match n with
  | 0 | 1 | _+2 => simp [atWidth,Mask.pair]

mutual
def infer (sig : Param.Sig) : Tree → Info
  | .imm | .var _ => ⟨empty,true⟩
  | .fn k _ _ _ t =>
    let q := infer sig t
    ⟨join ⟨k == .many,false,false,false⟩ q.toMask,k == .many⟩
  | .pair l r ts =>
    let q := args sig ts
    ⟨join (atWidth ([l,r].filter Grant.live).length q.result) q.toMask,q.result⟩
  | .node k _ _ ts =>
    let q := args sig ts
    ⟨q.toMask,!exclusive sig k && q.result⟩
  | .call t ts => ⟨join (infer sig t).toMask (args sig ts).toMask,true⟩
  | .split _ _ t body =>
    let q := infer sig body
    ⟨join (infer sig t).toMask q.toMask,q.result⟩
  | .dispatch _ t arms => ⟨join (infer sig t).toMask (methods sig arms),true⟩
def args (sig : Param.Sig) : Trees → Info
  | .nil => ⟨empty,true⟩
  | .cons t ts =>
    let l := infer sig t
    let r := args sig ts
    ⟨join l.toMask r.toMask,l.result && r.result⟩
def methods (sig : Param.Sig) : Methods → Mask
  | .nil => empty
  | .cons _ _ t arms => join (infer sig t).toMask (methods sig arms)
end

variable {sig : Param.Sig} {p : Program} {w h z : World} {terms ty : Names}
  {i : Nat} {ms : List Grant} {vs : List Value} {u : Mask}

def Fits (u l : Mask) :=
  (l.fn = true → u.fn = true) ∧ (∀ n, l.pair n = true → u.pair n = true)

@[simp] theorem fitsJoin {x y} : Fits u (join x y) ↔ Fits u x ∧ Fits u y := by
  have eq (n : Nat) : (join x y).pair n = (x.pair n || y.pair n) := by
    match n with
    | 0 | 1 | _+2 => rfl
  simp only [Fits,eq,Bool.or_eq_true]
  unfold join
  simp only [Bool.or_eq_true]
  grind

theorem arm {arms : Methods} {bits t} (ok : Fits u (methods sig arms))
    (hit : arms.atTag i = some (ms,bits,t)) : Fits u (infer sig t).toMask := by
  induction i generalizing arms with
  | zero => cases arms <;> cases hit; exact (fitsJoin.mp ok).1
  | succ i ih => cases arms <;> first | contradiction | exact ih (fitsJoin.mp ok).2 hit

def Eligible (sig : Param.Sig) (ty : Names) (v : Value) :=
  ∀ i, v = .ptr i → shareAt sig ty i

theorem children (len : vs.length = (ms.filter Grant.live).length)
    (grant : ∀ x ∈ paintValues ms vs, ∀ j, x.val = .ptr j → shareAt sig ty j) :
    ∀ v ∈ vs, Eligible sig ty v := by
  unfold paintValues at grant
  generalize ms.filter Grant.live = ls at grant len
  induction vs generalizing ls with
  | nil => simp
  | cons v vs ih =>
    cases ls with
    | nil => contradiction
    | cons m ls =>
      simp only [List.zipWith_cons_cons,List.forall_mem_cons] at grant
      exact List.forall_mem_cons.mpr ⟨grant.1,ih ls grant.2 (Nat.succ.inj len)⟩

theorem many {k m A src body caps} (typed : TypedWorld sig w terms ty)
    (hit : w[i]? = some (.fn k m A src body caps)) (sh : shareAt sig ty i) : k = .many := by
  obtain ⟨desc,j⟩ := typed _ _ hit
  generalize terms i = t at desc j
  cases desc
  obtain ⟨_,_,eq⟩ := j.form
  unfold shareAt at sh
  obtain ⟨_,path,test⟩ := sh.join eq.symm
  obtain ⟨_,_,rfl,_⟩ := path.pi
  cases k with
  | many => rfl
  | once => simp [OneContext.copies] at test

theorem family {key tag fs} (typed : TypedWorld sig w terms ty)
    (hit : w[i]? = some (.node key tag ms fs)) (sh : shareAt sig ty i) :
    exclusive sig key = false := by
  obtain ⟨desc,j⟩ := typed _ _ hit
  generalize terms i = t at desc j
  cases desc
  obtain ⟨_,_,_,_,_,eq⟩ := j.form
  unfold shareAt at sh
  obtain ⟨_,path,test⟩ := sh.join eq.symm
  obtain ⟨_,rfl,_⟩ := path.fam (.univ 0)
  unfold exclusive
  rw [OneContext.copies] at test
  split <;> split at test <;> simp_all


def accepts (sig : Param.Sig) (u : Mask) (shared : Prop) : Object → Prop
  | .fn _ _ _ _ body _ => Fits u (infer sig body).toMask ∧ (shared → u.fn = true)
  | .pair _ _ fs => shared → u.pair fs.length = true
  | .node .. => True

def Covered (sig : Param.Sig) (ty : Names) (u : Mask) (h : World) :=
  ∀ (i : Nat) o, h[i]? = some o → accepts sig u (shareAt sig ty i) o

theorem add {o} (old : Covered sig ty u h) (new : accepts sig u (shareAt sig ty h.length) o) :
    Covered sig ty u (h ++ [o]) := by
  intro i x hit
  by_cases lt : i < h.length
  · rw [List.getElem?_append_left lt] at hit
    exact old _ _ hit
  rw [List.getElem?_append_right (by omega)] at hit
  generalize eq : i - h.length = k at hit
  cases k <;> simp at hit
  rw [show i = h.length from by omega,← hit]
  exact new

theorem last {o} (pre : h ++ [o] <+: w) : w[h.length]? = some o := by
  obtain ⟨tail,rfl⟩ := pre
  rw [List.getElem?_append_left (by simp)]
  simp

-- Propagate a certificate over precisely the existing Eval derivation.
-- The induction on Apply obtains its body certificate from the callee.
def Run (sig : Param.Sig) (ty : Names) (u : Mask) (final h z : World)
    (pre result : Prop) :=
  h <+: z ∧ (z <+: final → Covered sig ty u h → pre → Covered sig ty u z ∧ result)

theorem account {t r out v} (typed : TypedWorld sig w terms ty)
    (ev : Eval (shareAt sig ty) h r t z out v) :
    Run sig ty u w h z (Fits u (infer sig t).toMask)
      (Eligible sig ty v → (infer sig t).result = true) := by
  induction ev using Eval.rec
    (motive_2 := fun h _ ts z _ vs _ => Run sig ty u w h z (Fits u (args sig ts).toMask)
      ((∀ v ∈ vs, Eligible sig ty v) → (args sig ts).result = true))
    (motive_3 := fun h _ _ z _ _ => Run sig ty u w h z True True)
    (motive_4 := fun _ arms h _ _ z _ _ => Run sig ty u w h z (Fits u (methods sig arms)) True)
    (motive_5 := fun _ arms h _ _ _ _ z _ _ _ => Run sig ty u w h z (Fits u (methods sig arms)) True) with
  | imm | var | nil => exact ⟨List.prefix_refl _,fun _ h _ => ⟨h,by simp [infer,args]⟩⟩
  | fn gather grant =>
    refine ⟨List.prefix_append _ _,fun pre old good => ?_⟩
    simp only [infer,fitsJoin] at good ⊢
    have cp := many typed (last pre)
    exact ⟨add old ⟨good.2,fun h => good.1.1 (by simp [cp h])⟩,
      fun h => by simp [cp (h _ rfl)]⟩
  | pair _ len grant ih =>
    refine ⟨ih.1.trans (List.prefix_append _ _),fun pre old good => ?_⟩
    simp only [infer,fitsJoin] at good ⊢
    obtain ⟨next,result⟩ := ih.2 ((List.prefix_append _ _).trans pre) old good.2
    have cp := fun sh => result (children len (fun x m => grant x m sh))
    exact ⟨add next (fun sh => good.1.2 _ (by simp only [paintValues,List.length_zipWith,len,Nat.min_self,atWidth_self]; exact cp sh)),fun h => cp (h _ rfl)⟩
  | node _ len grant ih =>
    refine ⟨ih.1.trans (List.prefix_append _ _),fun pre old good => ?_⟩
    simp only [infer] at good ⊢
    obtain ⟨next,result⟩ := ih.2 ((List.prefix_append _ _).trans pre) old good
    refine ⟨add next trivial,fun h => ?_⟩
    have sh := h _ rfl
    simp only [family typed (last pre) sh,Bool.not_false,Bool.true_and]
    exact result (children len (fun x m => grant x m sh))
  | call _ _ _ xs fn app =>
    refine ⟨xs.1.trans (fn.1.trans app.1),fun pre old good => ?_⟩
    simp only [infer,fitsJoin] at good
    have a := xs.2 (fn.1.trans (app.1.trans pre)) old good.2
    have b := fn.2 (app.1.trans pre) a.1 good.1
    exact ⟨(app.2 pre b.1 trivial).1,by simp [infer]⟩
  | split _ _ _ _ _ _ _ x body =>
    refine ⟨x.1.trans body.1,fun pre old good => ?_⟩
    simp only [infer,fitsJoin] at good ⊢
    exact body.2 pre (x.2 (body.1.trans pre) old good.1).1 good.2
  | dispatch _ _ _ x sel =>
    refine ⟨x.1.trans sel.1,fun pre old good => ?_⟩
    simp only [infer,fitsJoin] at good
    exact ⟨(sel.2 pre (x.2 (sel.1.trans pre) old good.1).1 good.2).1,by simp [infer]⟩
  | cons _ _ xs x =>
    refine ⟨xs.1.trans x.1,fun pre old good => ?_⟩
    simp only [args,fitsJoin] at good ⊢
    have a := xs.2 (x.1.trans pre) old good.2
    have b := x.2 pre a.1 good.1
    exact ⟨b.1,fun h => Bool.and_eq_true _ _ |>.mpr
      ⟨b.2 (h _ (.head _)),a.2 (fun _ m => h _ (.tail _ m))⟩⟩
  | select _ tag _ _ _ _ _ method feed =>
    refine ⟨method.1.trans feed.1,fun pre old good => ?_⟩
    exact feed.2 pre (method.2 (feed.1.trans pre) old (arm good tag)).1 good
  | done => exact ⟨List.prefix_refl _,fun _ h _ => ⟨h,trivial⟩⟩
  | direct _ _ app tail =>
    exact ⟨app.1.trans tail.1,fun pre old good =>
      tail.2 pre (app.2 (tail.1.trans pre) old trivial).1 good⟩
  | erased _ _ _ a b tail =>
    refine ⟨a.1.trans (b.1.trans tail.1),fun pre old good => ?_⟩
    have h := a.2 (b.1.trans (tail.1.trans pre)) old trivial
    exact tail.2 pre (b.2 (tail.1.trans pre) h.1 trivial).1 good
  | recurse _ _ _ _ _ _ a sel b tail =>
    refine ⟨a.1.trans (sel.1.trans (b.1.trans tail.1)),fun pre old good => ?_⟩
    have mid := b.1.trans (tail.1.trans pre)
    have h := a.2 (sel.1.trans mid) old trivial
    have k := sel.2 mid h.1 good
    exact tail.2 pre (b.2 (tail.1.trans pre) k.1 trivial).1 good
  | _ =>
    intro ev clear body
    rename_i get len safe ex allow
    exact ⟨body.1,fun pre old _ => ⟨(body.2 pre old (old _ _ get).1).1,trivial⟩⟩


theorem cover {t v} (typed : TypedWorld sig w terms ty)
    (ev : Eval (shareAt sig ty) [] [] t w [] v) :
    Covered sig ty (infer sig t).toMask w ∧ (Eligible sig ty v → (infer sig t).result = true) :=
  (account (u := (infer sig t).toMask) typed ev).2 (List.prefix_refl _) (by simp [Covered]) ⟨id,fun _ => id⟩

variable {a : History} {c d : Config}

def direct (sig : Param.Sig) (u : Mask) : Op → Bool
  | .app => !u.fn
  | .split l r => !u.pair ([l,r].filter Grant.live).length
  | .elim key _ => exclusive sig key
  | _ => false

def cut (sig : Param.Sig) (u : Mask) : Cut :=
  Live.headCut (fun _ => direct sig u)

-- Without extra information this is exactly the family-based policy.
theorem fallback (sig : Param.Sig) : cut sig ⟨true,true,true,true⟩ = Live.retire sig := by
  rw [Live.retire_eq]
  unfold cut
  apply congrArg Live.headCut
  funext i op
  cases op <;> try rfl
  rename_i l r
  simp only [direct,exclusiveElim]
  generalize ([l,r].filter Grant.live).length = n
  match n with
  | 0 | 1 | _+2 => rfl

theorem priv {op ops m tail} (typed : TypedWorld sig w terms ty)
    (rec : Records (shareAt sig ty) p w a) (ok : Covered sig ty u w)
    (r : Rule p.blocks c d) (pre : d.history <+: a)
    (code : c.code = op::ops) (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (yes : direct sig u op = true) : ¬shareAt sig ty i := by
  cases op <;> simp [direct] at yes
  · cases r with
    | new build _ _ => cases build <;> simp at code
    | openBox hit use =>
      obtain ⟨o,get,shape,_⟩ := rec _ _ _ (Flow.atPrefix pre hit)
      have can := ok _ _ get
      cases use <;> simp at code stack <;> cases shape <;> simp [accepts] at can <;> grind
    | _ => simp at code
  · cases r with
    | new build _ _ => cases build <;> simp at code
    | openBox hit use =>
      obtain ⟨o,get,shape,_⟩ := rec _ _ _ (Flow.atPrefix pre hit)
      have can := ok _ _ get
      cases use <;> simp at code stack
      cases shape
      simp [accepts] at can
      simp [Object.slots] at *
      grind
    | _ => simp at code
  · obtain ⟨j,fs,hit⟩ := Live.elimShape r code stack
    exact fromFamily typed rec (Flow.atPrefix pre hit) yes

theorem spent {op ops m tail f}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (ok : Covered sig ty u w)
    (r : Rule p.blocks c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail) (yes : direct sig u op = true) :
    i ∈ spend (shareAt sig ty) f c := by
  have no := priv typed rec ok r pre code stack yes
  cases op <;> simp [direct] at yes <;> simp [spend,code,stack,token,no]

theorem permit {f}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (ok : Covered sig ty u w)
    (law : Law (shareAt sig ty) a f) :
    PermittedCut (cut sig u) p.blocks (shareAt sig ty) f a :=
  Live.permitHead law (fun r pre code stack yes => spent typed rec ok r pre code stack yes)

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    CorrectUsing (cut d.fams.sig (infer d.fams.sig r).toMask) d t r := by
  apply checkedDerived gen
  rintro a v y ord ⟨b,book,_,ev,rec,path⟩
  obtain ⟨f,law⟩ := derive ord rec
  exact ⟨_,f,law,path,permit book.typed rec (cover book.typed ev).1 law⟩

def execute (d : Surface.Kernel) (t ty : UK2.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) :=
  Live.runUsing (fun r => cut d.fams.sig (infer d.fams.sig r).toMask) d t ty n passes

theorem success {d t ty n passes s v} (hit : PortCut.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) :=
  Live.successUsing (policy := fun r => cut d.fams.sig (infer d.fams.sig r).toMask) (fun g => PortCut.checked g) hit

theorem terminates (d : Surface.Kernel) (t ty : UK2.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, PortCut.execute d t ty m passes = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts t ty = true :=
  Live.terminatesUsing (policy := fun r => cut d.fams.sig (infer d.fams.sig r).toMask) (fun g => PortCut.checked g) passes

#print axioms terminates

theorem resultGuarantee {d t ty r} (gen : Prepared d t ty r)
    (no : (infer d.fams.sig r).result = false) :
    Ports.flag (Generate.ready d.log.tabled) .nil (Generate.Entry d t) = some false := by
  obtain ⟨a,v,y,b,_,book,ev,iff⟩ := Ports.checked gen
  obtain ⟨z,h⟩ := Ports.present (Generate.ready d.log.tabled) .nil (input gen.2.1 gen.1).has
  cases z with
  | false => exact h
  | true =>
    have yes := (cover book.typed ev).2 (fun i e => (iff i e).mp h)
    simp [no] at yes

#print axioms account
#print axioms spent
#print axioms success
#print axioms resultGuarantee
end Arena.PortCut
