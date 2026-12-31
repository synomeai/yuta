import Issued
namespace LocalRelease
open UK2 UK3 OneContext Param Yuta.Memory Arena PaidCode
open YutaUsage (Grant)

-- Sufficient negative test. In particular an open variable is never
-- considered unique merely because its context lacks a copyability mark.
def rigid (s : Sig) : Expr → Bool
  | .pi .once .. => true
  | .fam k _ => Flow.exclusive s k
  | .sigma l r A B => (l.consumes && rigid s A) || (r.consumes && rigid s B)
  | _ => false

variable {s : Sig} {A B x : Expr} {g : Ctx} {σ : UK3.Sub} {b : Book} {i : Nat}

theorem rigidSound {s : Sig} {A : Expr} (yes : rigid s A = true) (σ : UK3.Sub) (free : Nat → Bool) :
    ¬ Copyable s free (UK3.run σ A) := by
  cases A with
  | pi k m a t =>
    cases k <;> simp [rigid] at yes
    rw [runPi]
    rintro ⟨y,r,h⟩
    obtain ⟨_,_,rfl,_⟩ := r.pi
    simp [OneContext.copies] at h
  | fam k xs =>
    rw [runFam]
    rintro ⟨y,r,h⟩
    obtain ⟨_,rfl,_⟩ := r.fam (.var 0)
    cases e : s.find k with
    | none => simp [OneContext.copies,e] at h
    | some d =>
      have no : d.share = none := by simpa [rigid,Flow.exclusive,e] using yes
      simp [OneContext.copies,e,no] at h
  | sigma l r a t =>
    rw [runSigma]
    rintro ⟨y,red,h⟩
    obtain ⟨C,D,rfl,lc,rd⟩ := red.sigma
    simp only [OneContext.copies,Bool.and_eq_true,Bool.or_eq_true] at h
    simp [rigid] at yes
    rcases yes with ⟨m,ha⟩|⟨m,ht⟩
    · exact rigidSound ha σ free ⟨C,lc,h.1.resolve_left (by simpa using m)⟩
    · exact rigidSound ht (up σ) (OneContext.under l free) ⟨D,rd,h.2.resolve_left (by simpa using m)⟩
  | _ => simp [rigid] at yes
termination_by sizeOf A

theorem localPrivate {w} (tidy : Tidy s) (typed : Types s g x A)
    (maps : Param.Maps s σ g []) (red : Star (UK3.run σ x) w)
    (book : SoundBook s b) (point : Points b (.ptr i) w)
    (yes : rigid s A = true) : ¬shareAt s b.ty i := by
  obtain ⟨_,_,_,actual⟩ := point.lookup book
  have want := multiType tidy (substitution tidy typed maps) red
  exact fun sh => rigidSound yes σ (marks []) (Copyable.join sh (typeUnique actual want))


def opens : Op → Bool
  | .app | .split .. | .elim .. => true
  | _ => false

def decideAfter (s : Sig) (A : Expr) (op : Op) : After :=
  if opens op && rigid s A then .freeTop else .keep

open Yuta.Memory.Model in
theorem safe {w a bs c d op ops m tail f store past}
    (tidy : Tidy s) (typed : Types s g x A)
    (maps : Param.Maps s σ g []) (red : Star (UK3.run σ x) w)
    (book : SoundBook s b) (point : Points b (.ptr i) w)
    (rule : Rule bs c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (free : decideAfter s A op = .freeTop)
    (law : Flow.Law (shareAt s b.ty) a f) (valid : Arena.Valid c)
    (slots : SlotsOK (shareAt s b.ty) c.stack)
    (balance : Flow.Balance (shareAt s b.ty) f c past) (sound : Live.Sound d store) :
    Live.Sound d (Live.release store i) ∧ ¬Pop.Has (Live.release store i) i := by
  have h : opens op = true ∧ rigid s A = true := by simpa [decideAfter] using free
  have no := localPrivate tidy typed maps red book point h.2
  have used : i ∈ Flow.spend (shareAt s b.ty) f c := by
    obtain ⟨yes,_⟩ := h
    cases op <;> simp [opens] at yes <;> simp [Flow.spend,code,stack,Flow.token,no]
  have post := Flow.balanceStep law rule slots pre balance
  have gone := Flow.dead post law (Arena.preserve rule valid) pre
    (List.mem_append.mpr (.inr used))
  exact ⟨(Live.releaseIff sound).mpr gone,fun h =>
    ((Live.hasAfter (Live.exactGuard sound).sorted).mp h).1 rfl⟩

theorem usage {tr u r} {f : Nat → List Nat}
    (paid : Paid (Param.flat s) g x tr u) (stock : Stock s b g σ r u tr.reads)
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    Conserve.rights f (selectEnv tr.reads r) = Conserve.due f u r ∧
    (Conserve.due f u r ++ Conserve.rights f (burn tr.reads r)).Perm (Conserve.rights f r) :=
  Conserve.transfer paid.tracks (Conserve.ready stock empty)

def base (k : Surface.Kernel) (x a : Expr) :=
  (Direct.compile k x a).map (encode (Live.exclusiveElim k.fams.sig 0))

theorem base_eq (k : Surface.Kernel) (x a : Expr) (n : Nat) :
    (base k x a).bind (fun p => PaidCode.evaluate p n) = Conserve.execute k x a n := by
  unfold base Conserve.execute
  rw [Live.retire_eq]
  cases Direct.compile k x a with
  | none => rfl
  | some p => exact PaidCode.eval_eq _ p n

open Issued
open M1.Total (Each)
open ResourceAlgebra (backend Piece)
open Fused (Renaming next)

-- Only gen survives extraction. There is no second generator in Type.
structure Output (sig : Sig) (ctx : Ctx) (t : Expr) where
  gen : Renaming → Plan
  valid : ∃ c : WalkEmit.Code sig ctx t, ∀ r, Matches (gen r) (c.gen r)

variable {t : Expr}
noncomputable def Output.ref (o : Output s g t) := o.valid.choose

theorem Output.ok (o : Output s g t) (r) : Matches (o.gen r) (o.ref.gen r) :=
  o.valid.choose_spec r

-- Reuse the existing field and branch folds. The action parameter is
-- supplied at the elimination site, never guessed from stack positions.
def emit (a : After) : Fused.Algebra where
  Term := Plan
  Args := List Plan
  Arms := List Issued.Arm
  Result := Image
  var i := single (atom (· == i) (fun g => .load (Frag.loc g i)))
  imm := single (atom (fun _ => false) (fun _ => .unit))
  fn _ b _ t := single (fn b t.body)
  call f xs := single (make ⟨.app,a⟩ (f.body :: xs.map Plan.body))
  pair b c xs := Issued.build (.pack b c) [b,c] xs
  node k i ms xs := Issued.build (.intro k i ms) ms xs
  split b c x t := single (Issued.split b c a x.body t.body)
  dispatch k x arms := single (Issued.dispatch k a x.body arms)
  nil := []
  cons := List.cons
  empty := []
  branch ms bits m arms := ⟨ms,bits,m.body⟩ :: arms
  finish p := Issued.run p.body

abbrev ordinary := emit .keep

theorem inputs {ts} (cs : Each (Output s g) ts) (r : Renaming) (ms : List Grant) :
    InSync Matches (ordinary.inputs Output.gen r ms cs)
      (backend.inputs Fused.Code.gen r ms (cs.map fun _ c => c.ref)) := by
  induction cs generalizing ms with
  | nil => cases ms <;> exact .nil
  | cons c cs ih =>
    cases ms with
    | nil => exact .nil
    | cons m ms =>
      simp only [Each.map,Fused.Algebra.inputs]
      split
      · exact .cons (c.ok r) (ih ms)
      · exact ih ms

theorem methods {ts} (cs : Each (Output s g) ts) (r : Renaming) (k : String)
    (rs : List (UK2.Row × Nat)) (p : Routes) (a : After) :
    InSync ArmSim ((emit a).methods Output.gen k r rs p cs)
      (backend.methods Fused.Code.gen k r rs p (cs.map fun _ c => c.ref)) := by
  induction cs generalizing rs p with
  | nil => cases rs <;> cases p <;> exact .nil
  | cons c cs ih =>
    cases rs with
    | nil => exact .nil
    | cons row rs =>
      cases p with
      | nil => exact .nil
      | cons b p =>
        cases row
        exact .cons (.mk (c.ok r).1) (ih rs p)

def target : WalkWith.Target Output where
  variableCode := fun {s g} i =>
    ⟨ordinary.generators.variableCode (s := s) (g := g) i,
      ⟨WalkEmit.target.variableCode i,fun _ => single_ok ⟨rfl,fun _ _ => rfl⟩⟩⟩
  weaken a x := ⟨fun r => x.gen (fun i => r (i+1)),
    ⟨WalkEmit.target.weaken a x.ref,fun r => x.ok (fun i => r (i+1))⟩⟩
  erasedHead := fun {s g} t h =>
    ⟨ordinary.generators.erasedHead (s := s) (g := g) t h,
      ⟨WalkEmit.target.erasedHead t h,fun _ => single_ok ⟨rfl,fun _ _ => rfl⟩⟩⟩
  lambda := fun {s g k b a e} ok x =>
    ⟨ordinary.generators.lambda (g := g) (k := k) (b := b) (a := a) (e := e) ok x.gen,
      ⟨WalkEmit.target.lambda ok x.ref,fun r => single_ok (fn_ok b (x.ok (next r)).1)⟩⟩
  application := fun {s g f x k b a e} ok j u v =>
    let action := decideAfter s (.pi k b a e) .app
    ⟨(emit action).generators.application (x := x) ok j u.gen v.gen,
      ⟨WalkEmit.target.application ok j u.ref v.ref,fun r => by
        apply single_ok
        apply call_ok action (u.ok r).1
        cases hb : b.live <;>
          simp only [Fused.Algebra.inputs,hb,↓reduceIte,Bool.false_eq_true,emit,ResourceAlgebra.backend,List.map_nil,List.map_cons]
        · exact .nil
        · exact .cons (v.ok r).1 .nil⟩⟩
  pair := fun {s g a x y b c A B} j u v =>
    ⟨ordinary.generators.pair (s := s) (g := g) (x := x) (y := y) j u.gen v.gen,
      ⟨WalkEmit.target.pair j u.ref v.ref,fun r =>
        build_ok (.pack b c) [b,c] (inputs (ts := [x,y]) (.cons u (.cons v .nil)) r [b,c])⟩⟩
  decompose := fun {s g x b c a e m t} ok j u v =>
    let action := decideAfter s (.sigma b c a e) (.split b c)
    ⟨(emit action).generators.decompose (motive := m) (body := t) ok j u.gen v.gen,
      ⟨WalkEmit.target.decompose ok j u.ref v.ref,fun r =>
        single_ok (split_ok b c action (u.ok r).1 (v.ok (next (next r))).1)⟩⟩
  node := fun k i _ _ row key tag xs =>
    ⟨ordinary.construct Output.gen k i row xs,
      ⟨WalkEmit.target.node k i key tag (xs.map fun _ c => c.ref),fun r =>
        build_ok _ (Generate.modes k row) (inputs xs r _)⟩⟩
  dispatch := fun {s _} k p m _ _ f key bs x =>
    let a := decideAfter s (.fam k []) (.elim k [])
    ⟨(emit a).casesOf Output.gen k p f.shape.rows bs x.gen,
      ⟨WalkEmit.target.dispatch k p m key (bs.map fun _ c => c.ref) x.ref,fun r =>
        single_ok (dispatch_ok k a (x.ok r).1 (methods bs r k f.shape.rows.zipIdx p a))⟩⟩

-- These equations retain the exact decision, not just its erased opcode.
theorem appAction {k m A B y} (ok : Tidy s) (j : Types s g x (.pi k m A B))
    (f : Output s g x) (v : Output s g y) (r : Renaming) (env bs) :
    let xs := (f.gen r).body :: (if m.live then [(v.gen r).body] else [])
    let z := Issued.args xs env bs
    ((target.application ok j f v).gen r).body.code env bs =
      (z.1 ++ [⟨.app,decideAfter s (.pi k m A B) .app⟩],z.2) := by
  cases h : m.live <;>
    simp [target,emit,Fused.Algebra.generators,Fused.Algebra.inputs,h,single,make,Fused.Layout.make,Issued.args]

theorem splitAction {b c A B} (m : Expr) (ok : Tidy s) (j : Types s g x (.sigma b c A B))
    (u : Output s g x) (v : Output s (⟨c,B⟩::⟨b,A⟩::g) t) (r : Renaming) (env bs) :
    let z := (u.gen r).body.code env bs
    let w := (v.gen (next (next r))).body.code (Frag.extend [b,c] env) z.2
    ((target.decompose (motive := m) ok j u v).gen r).body.code env bs =
      (z.1 ++ [⟨.split b c,decideAfter s (.sigma b c A B) (.split b c)⟩] ++ w.1 ++
        plain (Frag.cleanup ([b,c].filter Grant.live).length),w.2) := by rfl

def compilePlan (k : Surface.Kernel) (x a : Expr) : Option Plan :=
  (Fused.compileSource target k x a).map fun res => res.term.gen id

def compileLocal (k : Surface.Kernel) (x a : Expr) : Option Image :=
  (compilePlan k x a).map fun p => Issued.run p.body

theorem generatedPlan {k x a p} (hit : compilePlan k x a = some p) :
    ∃ r u, Spends (flat k.fams.sig) [] (Generate.Entry k x) u ∧
      Paid (flat k.fams.sig) [] (Generate.Entry k x) r u ∧
      PaidCode.erase (Issued.run p.body) = r.lower.program ∧
      ∀ n, (p.lanes n).map erase = DerivationIR.splitAt n r := by
  obtain ⟨res,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  have valid := (Fused.source_ok target k x a).mp (Option.isSome_iff_exists.mpr ⟨res,h⟩)
  obtain ⟨r,gen⟩ := Option.isSome_iff_exists.mp ((Generate.accepted k x a).mpr valid)
  obtain ⟨whole,_,u,sp,paid⟩ := Generate.generates.mp gen
  have tree : TreeAt (flat k.fams.sig) (scope k.module.items).ctx (Generate.Entry k x) r := by
    rw [wholeCtx whole]; exact paid.tree
  have z := res.term.ok id
  rw [← res.term.ref.atId tree,ResourceAlgebra.Spec.correct] at z
  exact ⟨r,u,sp,paid,Issued.program z.1,z.2⟩

theorem generatedLocal {k x a img} (hit : compileLocal k x a = some img) :
    ∃ r u, Spends (flat k.fams.sig) [] (Generate.Entry k x) u ∧
      Paid (flat k.fams.sig) [] (Generate.Entry k x) r u ∧
      PaidCode.erase img = r.lower.program := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨r,u,sp,paid,eq,_⟩ := generatedPlan h
  exact ⟨r,u,sp,paid,eq⟩

theorem acceptedLocal (k : Surface.Kernel) (x a : Expr) :
    (compileLocal k x a).isSome = true ↔ Whole k.module.items ∧ k.accepts x a = true := by
  simp only [compileLocal,compilePlan,Option.isSome_map,Fused.source_ok]

theorem parallel {k x a p} (hit : compilePlan k x a = some p) (n : Nat) :
    let ps := (p.lanes n).map erase
    DerivationIR.SafePool k.fams.sig ps ps.length := by
  have ok := (acceptedLocal k x a).mp (by simp [compileLocal,hit])
  let input : RulesOnly.Input k x a := ⟨Generate.Entry k x,ok.1,ok.2,rfl⟩
  obtain ⟨r,u,sp,paid,_,eq⟩ := generatedPlan hit
  have lanes : RulesOnly.programs input n = DerivationIR.splitAt n r :=
    RulesOnly.emit_eq _ n _ _ paid
  simp only [eq,← lanes]
  exact RulesOnly.execute input n

#print axioms appAction
#print axioms splitAction
#print axioms generatedPlan
#print axioms parallel

-- Exact on a closed stable operand type, relative to the typed world.
theorem closedIff {w} (tidy : Tidy s) (typed : Types s [] x A) (normal : UK2.normal true A = true)
    (red : Star x w) (book : SoundBook s b) (point : Points b (.ptr i) w) :
    OneContext.copies s (marks []) A = true ↔ shareAt s b.ty i := by
  obtain ⟨_,_,_,actual⟩ := point.lookup book
  have eq := typeUnique actual (multiType tidy typed red)
  constructor
  · exact fun h => Copyable.join ⟨A,.refl,h⟩ eq.symm
  · intro sh
    obtain ⟨_,r,h⟩ := Copyable.join sh eq
    rwa [r.stable normal]


namespace Limit
open Model
def row : Arena.Row := (.node "Bit" 0,[])
def store : Pop.Store := ⟨1,[(0,row)]⟩
def loan : Yuta.Memory.Slot := ⟨reuse,.ptr 0⟩
def result : Yuta.Memory.Slot := ⟨linear,.unit⟩
def before (tail : Stack) : Config := ⟨[row],result::loan::tail,[.drop 1]⟩
def after (tail : Stack) : Config := ⟨[row],result::tail,[]⟩

theorem step (tail : Stack) : Rule [] (before tail) (after tail) :=
  Rule.drop (pre := [result]) (xs := tail) (m := reuse) (v := .ptr 0) (.inl rfl)

theorem covered (tail : Stack) (h : tail = [] ∨ tail = [loan]) :
    Live.Sound (before tail) store ∧ Live.Sound (after tail) store := by
  have guard : Live.Guard [row] store (fun j => j = 0) := by
    refine ⟨.cons (by decide) .nil,rfl,?_⟩
    intro j e
    subst j
    exact ⟨row,rfl,rfl,by simp [Live.Holds,row,vals]⟩
  refine ⟨⟨_,guard,?_⟩,⟨_,guard,?_⟩⟩ <;>
    rcases h with rfl|rfl <;> simp [before,after,Live.Holds,result,loan,vals]

theorem alone : Live.Sound (after []) (Live.release store 0) := by
  refine ⟨fun _ => False,⟨.nil,rfl,fun _ h => h.elim⟩,?_⟩
  simp [after,Live.Holds,result,vals]

theorem aliased : ¬Live.Sound (after [loan]) (Live.release store 0) := by
  intro h
  apply (Live.releaseIff (covered [loan] (.inr rfl)).2).mp h
  exact .root (by simp [after,vals,loan,result])

-- These are two abstract rule instances. No claim of reachability
-- from a particular closed term is needed for the local frame obstruction.
theorem noExact (A : Expr) (u : Uses) :
    ¬ ∃ choose : Expr → Uses → After, ∀ tail : Stack, (tail = [] ∨ tail = [loan]) →
      (choose A u = .freeTop ↔ Live.Sound (after tail) (Live.release store 0)) := by
  rintro ⟨_,h⟩
  exact aliased ((h [loan] (.inr rfl)).mp ((h [] (.inl rfl)).mpr alone))

end Limit


theorem same (k : Surface.Kernel) (x a : Expr) :
    (compileLocal k x a).map PaidCode.erase = (Fused.compile k x a).map Fused.Output.program := by
  rw [Fused.compile_eq,Direct.compile_eq]
  cases h : compileLocal k x a with
  | none =>
    have e := (acceptedLocal k x a).trans (Generate.accepted k x a).symm
    rw [h] at e
    cases gen : Generate.generate k x a <;> simp_all
  | some img =>
    obtain ⟨r,u,sp,p,eq⟩ := generatedLocal h
    obtain ⟨whole,ok⟩ := (acceptedLocal k x a).mp (Option.isSome_iff_exists.mpr ⟨img,h⟩)
    rw [Generate.generates.mpr ⟨whole,ok,u,sp,p⟩]
    simp [eq]

-- The operand type may have been normalized (app), exposed by
-- conversion (split), or recovered from the data declaration (elim).
open Yuta.Memory.Model in
theorem releaseStep {w a bs c d op ops m tail f store past}
    (tidy : Tidy s) (typed : Types s g x A) (head : Join A B)
    (maps : Param.Maps s σ g []) (red : Star (UK3.run σ x) w)
    (book : SoundBook s b) (point : Points b (.ptr i) w)
    (rule : Rule bs c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail)
    (law : Flow.Law (shareAt s b.ty) a f) (valid : Arena.Valid c)
    (slots : SlotsOK (shareAt s b.ty) c.stack)
    (balance : Flow.Balance (shareAt s b.ty) f c past) (sound : Live.Sound d store) :
    Live.Sound d (Pop.reclaim (PaidCode.release (decideAfter s B op) c.stack store) d.stack) := by
  apply Live.reclaimSafe _ (Arena.preserve rule valid)
  cases h : decideAfter s B op with
  | keep => exact sound
  | freeTop =>
    rw [stack]
    exact (safe tidy (typed.conv head) maps red book point rule pre code stack h law valid slots balance sound).1

#print axioms safe
#print axioms releaseStep
#print axioms generatedLocal
#print axioms same
#print axioms closedIff
#print axioms usage
#print axioms base_eq
#print axioms Limit.noExact
end LocalRelease
