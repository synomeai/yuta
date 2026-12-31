import Yuta.Kernel.Decide
import Yuta.Kernel.TelescopeSchema
import research.TypeDecision
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

-- This schema also studies environments with conflicting declarations.
abbrev Telescope (d : Env) (g : Ctx) := Yuta.Typing.TelescopeFor (Judges d g)

structure Schema (d : Env) : Prop where
  globalType : ∀ g, Formed d g → ∀ e ∈ d.globals, TypeOf d g e.binding.ty
  indices : ∀ g, Formed d g → ∀ k f, family d k = .ok f →
    Telescope d g [] (f.indices.map Binder.index)
  fields : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ r ∈ f.rows,
    Telescope d g [] (r.fields.map (Field.binding k))
  result : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ r ∈ f.rows,
    ∀ xs, Inst d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (Yuta.Term.subst xs.reverse)))
  motive : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ l,
    TypeOf d g (motiveTy k f l)
  arm : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ m l, Judges d g m (motiveTy k f l) →
    ∀ r i, f.rows[i]? = some r → ∀ bits s, branchScope k r bits m = .ok s →
    TypeOf d g (s.expected k i r m)
  target : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ m l, Judges d g m (motiveTy k f l) →
    ∀ x ix, TypeOf d g (.fam k ix) → Judges d g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

theorem emptySchema : Schema {} := by
  constructor
  · intro _ _ e h; contradiction
  all_goals intro _ _ k f h; simp [family,throw,throwThe] at h

theorem motiveLands (k f l) : Lands l (motiveTy k f l) := Lands.fold l _ _

variable {d : Env} {g : Ctx}
def against (ok : Basis d) (w : Formed d g) {x a} (u : TypeOf d g a)
    (r : Answer d g x) : Decidable (Judges d g x a) := by
  cases r with
  | no n => exact .isFalse fun j => n ⟨_,j⟩
  | yes t j v =>
    exact decidable_of_iff _ (exactTarget ok j (typeSN ok w v) (typeSN ok w u))

def args (ok : Basis d) (w : Formed d g) :
    (seen : List Expr) → (bs : Ctx) → Telescope d g seen bs →
    (xs : List Expr) → Yuta.Typing.Each (Answer d g) xs → Decidable (Inst d g seen bs xs)
  | _,[],_,[],_ => .isTrue .nil
  | _,[],_,_::_,_ | _,_::_,_,[],_ => .isFalse fun h => by cases h
  | seen,b::bs,tel,x::xs,.cons one ask => by
    cases against ok w tel.1 one with
    | isFalse n => exact .isFalse fun h => by cases h with | cons j _ => exact n j
    | isTrue j =>
      cases args ok w (x::seen) bs (tel.2 x j) xs ask with
      | isTrue tail => exact .isTrue (.cons j tail)
      | isFalse n => exact .isFalse fun h => by cases h with | cons _ z => exact n z

def methods (ok : Basis d) (sc : Schema d) (w : Formed d g)
    {k f m} {l} (found : family d k = .ok f) (mot : Judges d g m (motiveTy k f l)) :
    (cs : Yuta.Metatheory.Cases) →
    (∀ r i bits a, ((r,i),bits,a) ∈ cs → f.rows[i]? = some r) →
    Yuta.Typing.Each (fun z => Answer d g z.2.2) cs →
    Decidable (Methods d g k m cs)
  | [],_,_ => .isTrue .empty
  | ((r,i),bits,a)::cs,rows,.cons one ask => by
    cases h : branchScope k r bits m with
    | error _ => exact .isFalse fun e => by cases e with | branch eq _ _ => rw [h] at eq; contradiction
    | ok s =>
      have atRow := rows r i bits a (by simp)
      cases against ok w (sc.arm g w k f found m l mot r i atRow bits s h) one with
      | isFalse n =>
        exact .isFalse fun e => by
          cases e with
          | branch eq j _ => cases eq.symm.trans h; exact n j
      | isTrue j =>
        cases methods ok sc w found mot cs
          (fun r i b a e => rows r i b a (List.mem_cons_of_mem _ e)) ask with
        | isTrue rest => exact .isTrue (.branch h j rest)
        | isFalse n => exact .isFalse fun e => by cases e with | branch _ _ tail => exact n tail

def globalAnswer (sc : Schema d) (w : Formed d g) (k : String) : Answer d g (.global k) := by
  cases h : d.globals.zipIdx.find? (fun e => e.1.name == k) with
  | none =>
    apply Answer.no
    intro j
    obtain ⟨e,mem,eq,_⟩ := j.choose_spec.shape
    have n := List.find?_eq_none.mp h e mem
    simp [eq] at n
  | some e =>
    obtain ⟨b,i⟩ := e
    have mem := List.mem_of_find?_eq_some h
    have hit := List.find?_some h
    exact .yes _ (.global mem (eq_of_beq hit))
      (sc.globalType g w b (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)))

def familyAnswer (ok : Basis d) (sc : Schema d) (w : Formed d g)
    (k : String) (xs : List Expr) (ask : Yuta.Typing.Each (Answer d g) xs) : Answer d g (.fam k xs) := by
  cases e : family d k with
  | error _ =>
    exact .no fun j => by obtain ⟨_,h,_⟩ := j.choose_spec.shape; rw [e] at h; contradiction
  | ok f =>
    cases args ok w [] _ (sc.indices g w k f e) xs ask with
    | isTrue j => exact .yes _ (.fam e j) ⟨_,.univ⟩
    | isFalse bad =>
      exact .no fun j => by obtain ⟨_,h,a,_⟩ := j.choose_spec.shape; cases e.symm.trans h; exact bad a

def constructorAnswer (ok : Basis d) (sc : Schema d) (w : Formed d g)
    (k : String) (i : Nat) (xs : List Expr) (ask : Yuta.Typing.Each (Answer d g) xs) :
    Answer d g (.intro k i xs) := by
  cases e : family d k with
  | error _ =>
    exact .no fun j => by obtain ⟨_,_,h,_⟩ := j.choose_spec.shape; rw [e] at h; contradiction
  | ok f =>
    cases row : f.rows[i]? with
    | none =>
      exact .no fun j => by
        obtain ⟨_,_,h,r,_⟩ := j.choose_spec.shape; cases e.symm.trans h; rw [row] at r; contradiction
    | some r =>
      have mem := List.mem_of_getElem? row
      cases args ok w [] _ (sc.fields g w k f e r mem) xs ask with
      | isTrue j => exact .yes _ (.intro e row j) (sc.result g w k f e r mem xs j)
      | isFalse bad =>
        exact .no fun j => by
          obtain ⟨_,_,h,s,a,_⟩ := j.choose_spec.shape; cases e.symm.trans h; cases row.symm.trans s; exact bad a

def motiveOf (ok : Basis d) (sc : Schema d) (w : Formed d g)
    {k f m} (found : family d k = .ok f) (r : Answer d g m) :
    LevelAnswer (fun l => Judges d g m (motiveTy k f l)) := by
  cases r with
  | no n => exact .no fun ⟨_,j⟩ => n ⟨_,j⟩
  | yes t j v =>
    let sn := typeSN ok w v
    let l := motiveLevel (nf t sn)
    have r := reaches sn
    cases against ok w (sc.motive g w k f found l) (.yes t j v) with
    | isTrue z => exact .yes l z
    | isFalse bad =>
      refine .no fun ⟨i,z⟩ => bad ?_
      obtain ⟨_,u,q⟩ := r.1.join.symm.trans (uniqueByNames ok.names j z)
      have e := Compute.starSettled u r.2
      have h : l = i := Lands.level (e ▸ (motiveLands k f i).star q)
      rw [h]; exact z

def elimAnswer (ok : Basis d) (sc : Schema d) (w : Formed d g)
    (k : String) (p : Routes) (m : Expr) (bs : List Expr) (x : Expr)
    (mot : Answer d g m) (arms : Yuta.Typing.Each (Answer d g) bs) (arg : Answer d g x) :
    Answer d g (.elim k p m bs x) := by
  cases e : family d k with
  | error _ =>
    exact .no fun j => by obtain ⟨_,_,_,h,_⟩ := j.choose_spec.shape; rw [e] at h; contradiction
  | ok f =>
    have inv : Has d g (.elim k p m bs x) →
        p.length = f.rows.length ∧ bs.length = f.rows.length ∧
        (∃ l, Judges d g m (motiveTy k f l)) ∧ (∃ ix, Judges d g x (.fam k ix)) ∧
        Methods d g k m (f.rows.zipIdx.zip (p.zip bs)) := by
      intro j
      obtain ⟨_,ix,_,h,l,r,z,a,u,_⟩ := j.choose_spec.shape
      cases e.symm.trans h
      exact ⟨l,r,⟨_,z⟩,⟨ix,a⟩,u⟩
    if a : p.length = f.rows.length then
      if b : bs.length = f.rows.length then
        cases motiveOf ok sc w e mot with
        | no bad => exact .no fun j => bad (inv j).2.2.1
        | yes lv z =>
          cases arg with
          | no bad =>
            exact .no fun j => by obtain ⟨_,v⟩ := (inv j).2.2.2.1; exact bad ⟨_,v⟩
          | yes T v h =>
            let sn := typeSN ok w h
            have r := reaches sn
            have must : Has d g (.elim k p m bs x) → ∃ ix, nf T sn = .fam k ix := by
              intro j
              obtain ⟨ix,l⟩ := (inv j).2.2.2.1
              obtain ⟨_,u,t⟩ := r.1.join.symm.trans (uniqueByNames ok.names v l)
              obtain ⟨ys,q,_⟩ := t.fam m
              exact ⟨ys,(Compute.starSettled u r.2).trans q⟩
            cases n : nf T sn with
            | fam key ix =>
              if eq : key = k then
                subst key
                have toFam : Join T (.fam k ix) := n ▸ r.1.join
                cases methods ok sc w e z (f.rows.zipIdx.zip (p.zip bs))
                    (fun _ _ _ _ mem => List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1)
                    (arms.arms _ p) with
                | isFalse bad => exact .no fun j => bad (inv j).2.2.2.2
                | isTrue good =>
                  exact .yes _ (.elim e a b z v toFam good)
                    (sc.target g w k f e m lv z x ix (stepType ok h (show Star T (.fam k ix) from n ▸ r.1)) (v.conv toFam))
              else
                exact .no fun j => by
                  obtain ⟨_,q⟩ := must j
                  exact eq (Expr.fam.inj (n.symm.trans q)).1
            | _ => exact .no fun j => by obtain ⟨_,q⟩ := must j; rw [n] at q; contradiction
      else exact .no fun j => b (inv j).2.1
    else exact .no fun j => a (inv j).1
end Yuta.Decision.Total
