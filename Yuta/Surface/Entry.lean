import Yuta.Surface.Kernel
import Yuta.Kernel.Signature

/-! The entry of a name stays the entry of that name. The kernel counts its
entries from the newest one, so a term that was written before is moved when an
entry is added (`Kernel.entryExtend`), and stays as it is when a family is
added (`Kernel.entryPush`). Nothing else in it changes: writing
commutes with moving (`writeMove`). -/
namespace Surface
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory

mutual
/-- `t` stands under `n` binders, and every name in it, also of a family, is one of `P`. -/
def Says (P : String → Prop) (n : Nat) : Expr → Prop
  | .global k => P k
  | .univ _ => True
  | .var i => i < n
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => Says P n a ∧ Says P (n+1) t
  | .app f x => Says P n f ∧ Says P n x
  | .pack s x y => Says P n s ∧ Says P n x ∧ Says P n y
  | .split x m t => Says P n x ∧ Says P (n+1) m ∧ Says P (n+2) t
  | .fam k xs | .intro k _ xs => P k ∧ SaysAll P n xs
  | .elim k _ m bs x => P k ∧ Says P n m ∧ SaysAll P n bs ∧ Says P n x
def SaysAll (P : String → Prop) (n : Nat) : List Expr → Prop
  | [] => True
  | x::xs => Says P n x ∧ SaysAll P n xs
end

/-- The types of the first arguments stand each over the ones before it. -/
def Needs.Closed (f : Needs) : Prop :=
  f.types.length ≤ f.args.length ∧ ∀ i a, f.types[i]? = some a → fixedAt i a = true

/-- The first arguments, moved. -/
def Needs.move (s : Sub) (f : Needs) : Needs := {f with args := f.args.map (run s)}

theorem raisesVar (s : Sub) : ∀ n i, i < n → raises s n i = .var i
  | n+1,0,_ => rfl
  | n+1,i+1,h => by
    show lift 1 (raises s n i) = _
    rw [raisesVar s n i (by omega)]; simp [lift,mapVars]

theorem Needs.idleMove (f : Needs) (h : f.Closed) (c : YutaUsage.Calls) (s : Sub) (t : Expr) :
    (f.move s).idle c (run s t) = run s (f.idle c t) := by
  unfold Needs.idle Needs.move
  have all : ∀ q ∈ f.types.zipIdx, run s (subst (f.args.take q.2).reverse q.1) = subst ((f.args.map (run s)).take q.2).reverse q.1 := by
    rintro ⟨a,i⟩ m
    have e : f.types[i]? = some a := List.mem_zipIdx_iff_getElem?.mp m
    have l : i < f.types.length := (List.getElem?_eq_some_iff.mp e).choose
    have n : (f.args.take i).reverse.length = i := by simp; have := h.1; omega
    have r := runSub s (f.args.take i).reverse a
    rw [n,fixedRun (h.2 i a e)] at r
    simpa [List.map_reverse,List.map_take] using r
  generalize f.types.zipIdx = qs at all
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldr_cons,runLam]
    rw [ih fun q m => all q (.tail _ m),all q (.head _)]
    exact congrArg _ (runLift s 1 _).symm

section Move
variable {P : String → Prop} {r : Sub} {look look' : String → Nat → Expr} {needs needs' : String → Nat → Option Needs}

/-- Writing commutes with moving, for the names that move together. -/
theorem writeMove (names : ∀ k n, P k → look' k n = run (raises r n) (look k n))
    (first : ∀ k n, P k → needs' k n = (needs k n).map (·.move (raises r n)))
    (closed : ∀ k n f, P k → needs k n = some f → f.Closed) (t : Expr) :
    ∀ n, Says P n t → write look' needs' n t = run (raises r n) (write look needs n t) := by
  have getd : ∀ k n, P k → (needs' k n).getD {name := k} = ((needs k n).getD {name := k}).move (raises r n) := by
    intro k n p; rw [first k n p]; cases needs k n <;> rfl
  have shut : ∀ k n, P k → ((needs k n).getD {name := k}).Closed := by
    intro k n p; cases e : needs k n with
    | none => exact ⟨Nat.le_refl _,fun _ _ h => by simp at h⟩
    | some f => exact closed k n f p e
  induction t using Expr.rec (motive_2 := fun xs => ∀ n, SaysAll P n xs →
      writeAll look' needs' n xs = (writeAll look needs n xs).map (run (raises r n))) with
  | univ => intro n _; simp only [write,runUniv]
  | var i => intro n h; simp only [Says] at h; simp only [write,runVar,raisesVar r n i h]
  | global k => intro n h; simp only [Says] at h; simp only [write]; exact names k n h
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b =>
    intro n h; simp only [Says] at h
    simp only [write,runPi,runLam,runSigma]; rw [a n h.1,b (n+1) h.2]; rfl
  | app _ _ a b => intro n h; simp only [Says] at h; simp only [write,runApp]; rw [a n h.1,b n h.2]
  | pack _ _ _ a b c => intro n h; simp only [Says] at h; simp only [write,runPack]; rw [a n h.1,b n h.2.1,c n h.2.2]
  | split _ _ _ a b c =>
    intro n h; simp only [Says] at h
    simp only [write,runSplit]; rw [a n h.1,b (n+1) h.2.1,c (n+2) h.2.2]; rfl
  | fam k xs a =>
    intro n h; simp only [Says] at h
    simp only [write]; rw [first k n h.1]
    cases needs k n with
    | none => simp only [Option.map_none]; rw [runApps,a n h.2,names k n h.1]
    | some f => simp only [Option.map_some,runFam,List.map_append]; rw [a n h.2]; rfl
  | intro k j xs a =>
    intro n h; simp only [Says] at h
    simp only [write,runIntro,List.map_append]; rw [a n h.2,getd k n h.1]; rfl
  | elim k p m bs x a b c =>
    intro n h; simp only [Says] at h
    simp only [write,runElim]
    rw [getd k n h.1,a n h.2.1,b n h.2.2.1,c n h.2.2.2,Needs.idleMove _ (shut k n h.1)]
    congr 1
    · simp [Needs.move]
    · simp only [List.map_map]
      exact List.map_congr_left fun b _ => Needs.idleMove _ (shut k n h.1) ..
  | nil => rfl
  | cons _ _ a b => rename_i n h; simp only [SaysAll] at h; simp only [writeAll,List.map_cons]; rw [a n h.1,b n h.2]

end Move

theorem saysMono {P Q : String → Prop} (w : ∀ k, P k → Q k) (t : Expr) : ∀ {n}, Says P n t → Says Q n t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {n}, SaysAll P n xs → SaysAll Q n xs) with
  | nil => trivial
  | cons _ _ a b => rename_i h; simp only [SaysAll] at h ⊢; exact ⟨a h.1,b h.2⟩
  | var | univ => intro _ h; exact h
  | global => intro _ h; exact w _ h
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b | app _ _ a b =>
    intro n h; simp only [Says] at h ⊢; exact ⟨a h.1,b h.2⟩
  | pack _ _ _ a b c | split _ _ _ a b c => intro n h; simp only [Says] at h ⊢; exact ⟨a h.1,b h.2.1,c h.2.2⟩
  | fam _ _ a | intro _ _ _ a => intro n h; simp only [Says] at h ⊢; exact ⟨w _ h.1,a h.2⟩
  | elim _ _ _ _ _ a b c => intro n h; simp only [Says] at h ⊢; exact ⟨w _ h.1,a h.2.1,b h.2.2.1,c h.2.2.2⟩

theorem saysMore {P : String → Prop} (t : Expr) : ∀ {n m}, n ≤ m → Says P n t → Says P m t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {n m}, n ≤ m → SaysAll P n xs → SaysAll P m xs) with
  | nil => trivial
  | cons _ _ a b => rename_i l h; simp only [SaysAll] at h ⊢; exact ⟨a l h.1,b l h.2⟩
  | var i => intro n m l h; simp only [Says] at h ⊢; omega
  | univ => intros; trivial
  | global => intro _ _ _ h; exact h
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b =>
    intro n m l h; simp only [Says] at h ⊢; exact ⟨a l h.1,b (by omega) h.2⟩
  | app _ _ a b => intro n m l h; simp only [Says] at h ⊢; exact ⟨a l h.1,b l h.2⟩
  | pack _ _ _ a b c => intro n m l h; simp only [Says] at h ⊢; exact ⟨a l h.1,b l h.2.1,c l h.2.2⟩
  | split _ _ _ a b c => intro n m l h; simp only [Says] at h ⊢; exact ⟨a l h.1,b (by omega) h.2.1,c (by omega) h.2.2⟩
  | fam _ _ a | intro _ _ _ a => intro n m l h; simp only [Says] at h ⊢; exact ⟨h.1,a l h.2⟩
  | elim _ _ _ _ _ a b c => intro n m l h; simp only [Says] at h ⊢; exact ⟨h.1,a l h.2.1,b l h.2.2.1,c l h.2.2.2⟩

theorem raisesAt (s : Sub) : ∀ n i, raises s n (n+i) = lift n (s i)
  | 0,i => by rw [Nat.zero_add,lift_zero]; rfl
  | n+1,i => by
    rw [show n+1+i = (n+i)+1 by omega]
    show lift 1 (raises s n (n+i)) = _
    rw [raisesAt s n i,lift_add]

namespace Kernel

/-- Names of entries and of families. -/
def Has (d : Kernel) (k : String) : Prop := d.level.contains k = true ∨ d.needs.contains k = true

/-- What the lists beside the checked module say about it. -/
structure Tidy (d : Kernel) : Prop where
  level : ∀ k l, d.level.get? k = some l → l < d.module.items.length
  closed : ∀ k f, d.needs.get? k = some f → f.Closed ∧ ∀ a ∈ f.args, Says d.Has 0 a

/-- The entries of `d` stand in `e` where `r` says, and its families mean the same. -/
structure Moves (d e : Kernel) (r : Sub) : Prop where
  look : ∀ k n, d.Has k → e.look k n = run (raises r n) (d.look k n)
  needs : ∀ k, d.Has k → e.needs.get? k = d.needs.get? k

theorem bindMove {d e : Kernel} {r : Sub} (m : d.Moves e r) (n : Nat) (f : Needs) (h : ∀ a ∈ f.args, Says d.Has 0 a) :
    f.bind e.look n = (f.bind d.look n).move (raises r n) := by
  unfold Needs.bind
  split
  · rename_i e; rw [List.isEmpty_iff] at e; cases f; simp_all [Needs.move]
  · simp only [Needs.move,List.map_map]
    congr 1
    refine List.map_congr_left fun a q => ?_
    refine writeMove (P := d.Has) m.look (fun k _ _ => by simp [Needs.move]) (fun k n f _ e => ?_) a n (saysMore a (Nat.zero_le _) (h a q))
    cases e; exact ⟨Nat.le_refl _,fun _ _ h => by simp at h⟩

/-- A term says the same in `e`, at its new places. -/
theorem entryMove {d e : Kernel} {r : Sub} (t : d.Tidy) (m : d.Moves e r) {n x} (h : Says d.Has n x) :
    e.writeAt n x = run (raises r n) (d.writeAt n x) := by
  refine writeMove (P := d.Has) m.look (fun k n p => ?_) (fun k n f _ q => ?_) x n h
  · simp only [m.needs k p]
    cases q : d.needs.get? k with
    | none => rfl
    | some f => simp only [Option.map_some]; rw [bindMove m n f (t.closed k f q).2]
  · obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp q
    have c := (t.closed k g found).1
    unfold Needs.bind
    split
    · exact c
    · exact ⟨by simpa using c.1,c.2⟩

/-- One more entry, with a new name, moves the others by one. -/
theorem extendMoves {d e : Kernel} (t : d.Tidy) {name i} (new : ¬ d.Has name)
    (level : e.level = d.level.insert name d.module.items.length) (items : e.module.items = i::d.module.items)
    (needs : e.needs = d.needs) : d.Moves e (fun i => .var (i+1)) := by
  have ne : ∀ k, d.Has k → (name == k) = false := fun k p => by
    cases q : name == k with
    | false => rfl
    | true => rw [eq_of_beq q] at new; exact absurd p new
  refine ⟨fun k n p => ?_,fun k _ => by rw [needs]⟩
  unfold look
  rw [level,items,Std.HashMap.get?_eq_getElem?,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,ne k p]
  simp only [Bool.false_eq_true,ite_false]
  cases q : d.level[k]? with
  | none => simp only [runGlobal]
  | some l =>
    have b := t.level k l (by rw [Std.HashMap.get?_eq_getElem?]; exact q)
    simp only [runVar,raisesAt,List.length_cons]
    simp only [lift,mapVars,Nat.not_lt_zero,ite_false]
    congr 1; omega

theorem entryExtend {d e : Kernel} (t : d.Tidy) {name i} (f : Kernel → Kernel)
    (keeps : ∀ c, (f c).level = c.level ∧ (f c).module.items = c.module.items ∧ (f c).needs = c.needs)
    (new : ¬ d.Has name) (made : d.extend name i f = some e) {x} (h : Says d.Has 0 x) :
    e.entry x = lift 1 (d.entry x) := by
  unfold extend at made
  obtain ⟨m,q,made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  have items : m.items = i::d.module.items := by
    unfold Yuta.Admission.Module.push at q
    split at q <;> cases q
    rfl
  obtain ⟨a,b,c⟩ := keeps {d with module := m, level := d.level.insert name d.module.items.length}
  have mv := extendMoves (e := f {d with module := m, level := d.level.insert name d.module.items.length}) t new a (b.trans items) c
  rw [← runShift 1]
  exact entryMove t mv h

theorem tidyEmpty : ({log := .nil, module := .empty} : Kernel).Tidy :=
  ⟨fun k l h => by simp at h,fun k f h => by simp at h⟩

/-- Adding an entry keeps the lists right. -/
theorem tidyExtend {d e : Kernel} (t : d.Tidy) {name i} (level : e.level = d.level.insert name d.module.items.length)
    (items : e.module.items = i::d.module.items) (needs : e.needs = d.needs) : e.Tidy := by
  have w : ∀ k, d.Has k → e.Has k := fun k h => by
    unfold Has at h ⊢; rw [level,needs,Std.HashMap.contains_insert]; rcases h with h | h <;> simp [h]
  refine ⟨fun k l h => ?_,fun k f h => ?_⟩
  · rw [level,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at h
    rw [items,List.length_cons]
    split at h
    · cases h; omega
    · have := t.level k l (by rw [Std.HashMap.get?_eq_getElem?]; exact h); omega
  · rw [needs] at h
    exact ⟨(t.closed k f h).1,fun a m => saysMono w a ((t.closed k f h).2 a m)⟩

theorem raisesId : ∀ n, raises .var n = .var
  | 0 => rfl
  | n+1 => by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      show lift 1 (raises .var n i) = _
      rw [raisesId n]; simp [lift,mapVars]

theorem runId (t : Expr) : run .var t = t := (congrFun (runShift 0) t).trans (lift_zero t)

/-- A new family, or a bigger table, moves nothing. -/
theorem needsMoves {d e : Kernel} {name n} (new : ¬ d.Has name) (level : e.level = d.level)
    (items : e.module.items = d.module.items) (needs : e.needs = d.needs.insert name n) : d.Moves e .var := by
  refine ⟨fun k i _ => ?_,fun k p => ?_⟩
  · rw [raisesId,runId]; unfold look; rw [level,items]
  · have ne : (name == k) = false := by
      cases q : name == k with
      | false => rfl
      | true => rw [eq_of_beq q] at new; exact absurd p new
    rw [needs,Std.HashMap.get?_eq_getElem?,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,ne]
    simp

theorem entryStays {d e : Kernel} (t : d.Tidy) (m : d.Moves e .var) {x} (h : Says d.Has 0 x) : e.entry x = d.entry x := by
  have r := entryMove t m h
  rw [raisesId,runId] at r
  exact r

/-- A family with a new name leaves every term that was written before as it is. -/
theorem entryFamily {d e : Kernel} (t : d.Tidy) {name f need n} (new : ¬ d.Has name)
    (made : d.family name f need n = some e) {x} (h : Says d.Has 0 x) : e.entry x = d.entry x := by
  unfold family at made
  dsimp only at made
  split at made
  · have made := Option.some.inj made
    exact entryStays (e := e) t (needsMoves new (by rw [← made]) (by rw [← made]) (by rw [← made])) h
  split at made
  · cases made
  · have made := Option.some.inj made
    exact entryStays (e := e) t (needsMoves new (by rw [← made]) (by rw [← made]; rfl) (by rw [← made])) h

theorem adoptSame {d e : Kernel} {T} (made : d.adopt T = some e) :
    e.level = d.level ∧ e.module.items = d.module.items ∧ e.needs = d.needs := by
  unfold adopt at made
  obtain ⟨u,_,made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  exact ⟨rfl,rfl,rfl⟩

/-- So does a name for a family that the table has already. -/
theorem entryAlias {d e : Kernel} (t : d.Tidy) {k share f a} (new : ¬ d.Has k)
    (made : d.alias k share f a = some e) {x} (h : Says d.Has 0 x) : e.entry x = d.entry x := by
  have last : ∀ c : Kernel, c.level = d.level → c.module.items = d.module.items → c.needs = d.needs →
      (do let g ← c.fams.sig.find a.name
          let n : Needs := ⟨a.name,a.args.map (c.explicit ∘ c.view.act),g.shape.indices.take g.params⟩
          let c := {c with needs := c.needs.insert k n}
          guard (c.agrees n g share f)
          return c) = some e → e.entry x = d.entry x := by
    intro c l i n made
    obtain ⟨g,_,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    have made := Option.some.inj made
    exact entryStays (e := e) t (needsMoves new (by rw [← made]; exact l) (by rw [← made]; exact i) (by rw [← made,← n])) h
  unfold alias at made
  split at made
  · exact last d rfl rfl rfl made
  · obtain ⟨c,q,made⟩ := Option.bind_eq_some_iff.mp made
    exact last c (adoptSame q).1 (adoptSame q).2.1 (adoptSame q).2.2 made

/-- **Whatever is declared next**, under a new name, a term that was accepted
before stands for the same entry, counted from the newest one. -/
theorem entryPush {d e : Kernel} (t : d.Tidy) {m : Made}
    (new : ¬ d.Has (match m with | .data k .. | .const k .. => k))
    (made : d.push m = some e) {x} (h : Says d.Has 0 x) :
    e.entry x = d.entry x ∨ e.entry x = lift 1 (d.entry x) := by
  unfold push at made
  cases m with
  | const k b body =>
    dsimp only at made new
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    refine .inr (entryExtend t _ (fun c => ?_) new made h)
    cases body <;> exact ⟨rfl,rfl,rfl⟩
  | data k share hole f known =>
    dsimp only at made new
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · refine .inr (entryExtend t _ ?_ new made h)
      exact fun _ => ⟨rfl,rfl,rfl⟩
    · split at made
      · rename_i q
        obtain ⟨a,_,q⟩ := Option.bind_eq_some_iff.mp q
        cases made
        exact .inl (entryAlias t new q h)
      · exact .inl (entryFamily t new made h)

end Kernel
#print axioms Kernel.entryPush
end Surface
