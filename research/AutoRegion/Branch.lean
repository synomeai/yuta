import Deforest

/-! Discharge one Cut.Law for any number of recursive fields. Repeated
binders are ordered (child, result) by Machine.feed. Keep results only. -/
namespace AutoRegion.Cut
open Surface.Machine Yuta.Term Yuta.Metatheory Fusion Deforest

def nest : Nat → Code → Code
  | 0,b => b
  | n+1,b => .fn (.fn (nest n b))

def stack : List Value → List Value → List Value → List Value
  | x::xs,y::ys,g => stack xs ys (y::x::g)
  | _,_,g => g

def refs : Nat → List Code
  | 0 => []
  | n+1 => .slot (n*2)::refs n

def liftTwo (ρ : Slots) : Slots
  | 0 => some 0
  | 1 => none
  | i+2 => (ρ i).map (·+2)

def under : Nat → Slots → Slots
  | 0,ρ => ρ
  | n+1,ρ => under n (liftTwo ρ)

theorem stacks {ρ g h} (fit : Fits ρ g h) {xs ys zs : List Value}
    (a : xs.length = ys.length) (b : ys.length = zs.length) :
    Fits (under ys.length ρ) (stack ys zs g) (stack xs zs h) := by
  induction ys generalizing g h xs zs ρ with
  | nil =>
    simp at a b
    subst_vars
    exact fit
  | cons y ys ih =>
    cases xs <;> cases zs <;> simp at a b
    rename_i x xs z zs
    apply ih (ρ := liftTwo ρ) (g := z::y::g) (h := z::x::h) _ a b
    intro i j e
    match i with
    | 0 | 1 => simp [liftTwo] at e <;> subst j <;> rfl
    | i+2 =>
      simp [liftTwo] at e
      obtain ⟨k,hk,rfl⟩ := e
      exact fit i k hk

theorem below {xs ys : List Value} (len : xs.length = ys.length) (g : List Value) (i : Nat) :
    (stack xs ys g)[xs.length*2+i]? = g[i]? := by
  induction xs generalizing ys g i with
  | nil => simp [stack]
  | cons x xs ih =>
    cases ys <;> simp at len
    rename_i y ys
    simpa [stack,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih len (y::x::g) (i+2)

theorem readRefs {xs ys : List Value} (len : xs.length = ys.length) (g n) :
    (refs xs.length).mapM (evalAt (n+1) (stack xs ys g)) = .ok ys := by
  induction xs generalizing ys g with
  | nil => cases ys <;> simp at len; rfl
  | cons x xs ih =>
    cases ys <;> simp at len
    rename_i y ys
    have h := below len (y::x::g) 0
    simp only [Nat.add_zero,List.getElem?_cons_zero] at h
    simp only [List.length_cons,refs,stack,List.mapM_cons,bindOK,pureOK]
    exact ⟨y,by simp [evalAt,evalWith,lookupSlot,h,pureOK],ys,ih len _,rfl⟩

theorem recursiveRow (xs : List Value) (g b n p) :
    row (n+1) g (nest xs.length b) (List.replicate xs.length true) xs p =
    (do let ys ← xs.mapM p; evalAt (n+1) (stack xs ys g) b) := by
  induction xs generalizing g with
  | nil => simp [row,feed,nest,stack]
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,nest,row,List.zip_cons_cons,
      evalWith.eq_def strict (n+1) _ (.fn _),pure_bind,feed,Eval.field,enter,Eval.beta,ite_true]
    simp only [row] at ih
    simp only [List.mapM_cons,bind_assoc,pure_bind,stack,ih]

theorem chainMap {p q r : K} {xs ys zs : List Value}
    (ih : ∀ x ∈ xs, Composes p q r x)
    (a : xs.mapM p = .ok ys) (b : ys.mapM q = .ok zs) :
    xs.mapM r = .ok zs ∧ xs.length = ys.length ∧ ys.length = zs.length := by
  induction xs generalizing ys zs with
  | nil => simp [pureOK] at a; subst ys; simp [pureOK] at b; subst zs; exact ⟨rfl,rfl,rfl⟩
  | cons x xs recu =>
    simp only [List.mapM_cons,bindOK,pureOK] at a
    obtain ⟨y,hy,ys,ey,rfl⟩ := a
    simp only [List.mapM_cons,bindOK,pureOK] at b
    obtain ⟨z,hz,zs,ez,rfl⟩ := b
    obtain ⟨t,l,u⟩ := recu (fun v m => ih v (by simp [m])) ey ez
    simp only [List.mapM_cons,bindOK,pureOK,List.length_cons,l,u]
    exact ⟨⟨z,ih x (by simp) _ (bindOK.mpr ⟨_,hy,hz⟩),_,t,rfl⟩,trivial,trivial⟩

theorem mapLen {p : K} {xs ys : List Value} (a : xs.mapM p = .ok ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp [pureOK] at a; subst ys; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at a
    obtain ⟨_,_,_,e,rfl⟩ := a
    exact congrArg Nat.succ (ih e)

theorem forkLaw {j k f b d n ρ h u} (g) (fit : Fits ρ h u)
    (ren : move (under n ρ) d b = some f) :
    Law g h u j (List.replicate n true) (List.replicate n true)
      (nest n (.node k j (refs n))) (nest n b) (nest n f) := by
  intro m xs p q r len ih next use v ev
  simp only [List.length_replicate] at len
  subst n
  cases m with
  | zero => contradiction
  | succ m =>
    rw [recursiveRow] at ev
    obtain ⟨y,hy,res⟩ := bindOK.mp ev
    obtain ⟨ys,ey,build⟩ := bindOK.mp hy
    have len := mapLen ey
    simp only [evalAt,evalWith.eq_def strict (m+1),bindOK,pureOK] at build
    obtain ⟨vs,e,rfl⟩ := build
    have eq := Keeps.mapM (fun c => (evalNext m).1 (stack xs ys g) c) _ _ e
    rw [readRefs len] at eq
    cases eq
    rw [use,len,recursiveRow] at res
    obtain ⟨zs,ez,body⟩ := bindOK.mp res
    have all : ∀ x ∈ xs, Composes p q r x := by
      intro x mem
      apply ih
      clear ih ren ey len ev e res body ez use hy
      induction xs with
      | nil => contradiction
      | cons a xs recu =>
        simp only [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.mem_cons]
        rcases List.mem_cons.mp mem with rfl|inTail
        · exact .inl rfl
        · exact .inr (recu inTail)
    obtain ⟨ur,_,sz⟩ := chainMap all ey ez
    rw [recursiveRow]
    rw [len] at ren
    exact bindOK.mpr ⟨_,ur,(evalNext _).1 _ _ _ (moved ren (stacks fit len sz) _ _ body)⟩

-- A nonrecursive payload can be transformed by arbitrary movable code.
def payload (j : Nat) (f : Code) (k : String) := Code.fn (.node k j [f])
def oneSlots (i : Nat) : Slots
  | 0 => some 0
  | 1 => none
  | l+2 => some (i+1+l+2)
def useSlots (i : Nat) : Slots
  | 0 => some 0
  | 1 => none
  | l+2 => some (i+1+l+3)

theorem oneFits (g : List Value) (i x a w) :
    Fits (oneSlots i) (x::a::g.drop (i+1)) (x::w::g) := by
  intro l j e
  match l with
  | 0 | 1 | _+2 => simp [oneSlots] at e <;> subst j <;> simp

theorem useFits (g : List Value) (i y a x w) :
    Fits (useSlots i) (y::a::g.drop (i+1)) (y::x::w::g) := by
  intro l j e
  match l with
  | 0 | 1 | _+2 => simp [useSlots] at e <;> subst j <;> simp

theorem leafLaw {j k f b f' b' d i l} (g : List Value) (a u w)
    (mf : move (oneSlots i) d f = some f') (mb : move (useSlots l) d b = some b') :
    Law (a::g.drop (i+1)) (u::g.drop (l+1)) (w::g) j [false] [false]
      (payload j f k) (.fn b) (.fn (bindHead f' b')) := by
  intro n xs p q r len _ next use v ev
  match xs with
  | [x] =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp [row,payload,evalAt,evalWith.eq_def strict (n+1) _ (.fn _),feed,Eval.field,enter,Eval.beta] at ev
      obtain ⟨y,hy,res⟩ := bindOK.mp ev
      simp only [evalWith.eq_def strict (n+1),List.mapM_cons,List.mapM_nil,bindOK,pureOK] at hy
      obtain ⟨_,⟨t,et,_,rfl,rfl⟩,rfl⟩ := hy
      rw [use] at res
      simp [row,evalAt,evalWith.eq_def strict (n+1) _ (.fn _),feed,Eval.field,enter,Eval.beta] at res
      simp [row,evalAt,evalWith.eq_def strict (n+2) _ (.fn _),feed,Eval.field,enter,Eval.beta]
      exact bound (moved mf (oneFits g i x a w) _ _ et) (moved mb (useFits g l t u x w) _ _ res)
  | [] | _::_::_ => simp at len

-- One transformed payload and one recursive field. Reuse the list
-- implementation's slot and binder lemmas, with no assumption on the tag.
def limb (j : Nat) (k : String) (f : Code) :=
  Code.fn (.fn (.fn (.node k j [f,.slot 0])))
def stepArm (r : Bool) (b : Code) := Code.fn (.fn (if r then .fn b else b))

theorem pairRow (n g b x t p) :
    row (n+1) g (stepArm true b) [false,true] [x,t] p =
      (do let v ← p t; evalAt (n+1) (v::t::x::g) b) := by
  simp [row,stepArm,evalAt,evalWith.eq_def strict (n+1) _ (.fn _),feed,Eval.field,enter,Eval.beta]

theorem headRow (n g b x t p) :
    row (n+1) g (stepArm false b) [false,false] [x,t] p =
      evalAt (n+1) (t::x::g) b := by
  simp [row,stepArm,evalAt,evalWith.eq_def strict (n+1) _ (.fn _),feed,Eval.field,enter,Eval.beta]

theorem limbLaw {j k f b f' b' d i l recurs} (g : List Value) (a u w)
    (mf : move (mapSlots i recurs) d f = some f')
    (mb : move (if recurs then foldSlots l else firstSlots l) d b = some b') :
    Law (a::g.drop (i+1)) (u::g.drop (l+1)) (w::g) j [false,true] [false,recurs]
      (limb j k f) (stepArm recurs b) (stepArm recurs (bindHead f' b')) := by
  intro n xs p q r len ih next use v ev
  match xs with
  | [x,t] =>
    cases n with
    | zero => contradiction
    | succ n =>
      change (row _ _ (stepArm true (.node k j [f,.slot 0])) _ _ _ >>= _) = _ at ev
      rw [pairRow] at ev
      obtain ⟨made,hy,res⟩ := bindOK.mp ev
      obtain ⟨s,es,build⟩ := bindOK.mp hy
      have shape : ∃ y, evalAt n (s::t::x::a::g.drop (i+1)) f = .ok y ∧
          made = Value.node k j [y,s] := by
        cases n with
        | zero => simp [evalAt,evalWith,List.mapM_cons,bindOK] at build
        | succ n =>
          simp only [evalAt,evalWith.eq_def strict (n+2),List.mapM_cons,List.mapM_nil,bindOK,pureOK] at build
          obtain ⟨_,⟨y,e,_,⟨_,z,_,rfl,rfl⟩,rfl⟩,rfl⟩ := build
          simp [evalWith,pureOK] at z
          subst_vars; exact ⟨_,e,rfl⟩
      obtain ⟨y,ey,rfl⟩ := shape
      rw [use] at res
      cases recurs with
      | false =>
        rw [headRow] at res ⊢
        exact bound (moved mf (shortFits g i s t x a t w) _ _ ey)
          (moved mb (firstFits g l s y u t x w) _ _ res)
      | true =>
        rw [pairRow] at res ⊢
        obtain ⟨z,ez,body⟩ := bindOK.mp res
        exact bindOK.mpr ⟨z,ih t (by simp) z (bindOK.mpr ⟨s,es,ez⟩),
          bound (moved mf (headFits g i s t x a z t w) _ _ ey)
            (moved mb (stepFits g l z s y u t x w) _ _ body)⟩
  | [] | [_] | _::_::_::_ => simp at len
end AutoRegion.Cut
