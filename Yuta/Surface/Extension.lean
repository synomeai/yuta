import Yuta.Surface.Kernel

/-! The generic instance often extends the current table by one family.
Linked parts may also share the whole table. -/
namespace Surface.Extension
open OneContext UK2
open _root_.Param (Decl)

variable {D L : Fams}

def same : {D L : Fams} → Log D → Log L → Bool
  | _,_,.nil,.nil => true
  | _,_,.push d f ns _,.push l g ms _ => f == g && ns == ms && same d l
  | _,_,_,_ => false

theorem same_eq (d : Log D) (l : Log L) (h : same d l = true) : D = L := by
  induction d generalizing L with
  | nil => cases l <;> simp_all [same]
  | push d f ns ok ih =>
    cases l with
    | nil => contradiction
    | push l g ms ok' =>
      simp only [same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1,h.1.2,ih l h.2]

theorem included (l : Log L) (d : Log D) (w : Larger D L) :
    OneContext.union l d = some ⟨L,l,w,.refl L⟩ := by
  induction d with
  | nil => rfl
  | @push D d f need ok ih =>
    have sub := (Larger.refl D).more (f := f) need ok.1.1.2.1
    have hit : (D.push f need).sig.find f.name = some (declStill f) := by
      simp [Fams.push,findData,declStill]
    have name := w.find _ _ hit
    have mark : L.need f.name = need := by rw [w.need _ _ hit]; simp [Fams.push]
    rw [OneContext.union,ih (sub.trans w)]
    simp [ok.1.1.1,mark]
    split
    · grind
    · rename_i g e
      have eg := Option.some.inj (e.symm.trans name)
      subst g
      simp [mark]

def larger (d : Log D) : {L : Fams} → Log L → Option (PLift (Larger D L))
  | _,.nil => none
  | _,.push l f ms ok =>
    if h : same d l then
      some ⟨by rw [same_eq d l h]; exact (Larger.refl _).more ms ok.1.1.2.1⟩
    else none

def join (l : Log L) (d : Log D) : Option (Union D L) :=
  if h : same d l then
    some ⟨L,l,by rw [same_eq d l h]; exact .refl _,.refl L⟩
  else match larger d l with
  | some ⟨w⟩ => some ⟨L,l,w,.refl L⟩
  | none => OneContext.union l d

theorem join_eq (l : Log L) (d : Log D) : join l d = OneContext.union l d := by
  unfold join
  split
  · rename_i h
    exact (included l d (by rw [same_eq d l h]; exact .refl _)).symm
  cases larger d l with
  | none => rfl
  | some w => exact (included l d w.down).symm

def cost : {D L : Fams} → Log D → Log L → Bool × Nat
  | _,_,.nil,.nil => (true,0)
  | _,_,.push d f ns _,.push l g ms _ =>
    if f == g && ns == ms then
      let r := cost d l
      (r.1,r.2+1)
    else (false,1)
  | _,_,_,_ => (false,0)

theorem cost_ok (d : Log D) (l : Log L) :
    (cost d l).1 = same d l ∧ (cost d l).2 ≤ D.sig.fams.length := by
  induction d generalizing L with
  | nil => cases l <;> simp [cost,same]
  | push d f ns ok ih =>
    cases l with
    | nil => simp [cost,same]
    | push l g ms ok' =>
      specialize ih l
      cases h : f == g && ns == ms <;>
        simp only [cost,same,h,Bool.false_eq_true,↓reduceIte,Fams.push,Param.Sig.data] <;>
        simp [ih]

/-- Count comparisons of log entries. The general union on failure is separate. -/
def comparisons (d : Log D) : {L : Fams} → Log L → Nat
  | _,.nil => 0
  | _,.push l _ _ _ => (cost d l).2

def counted (l : Log L) (d : Log D) :=
  (join l d, (cost d l).2 + if (cost d l).1 then 0 else comparisons d l)

theorem counted_ok (l : Log L) (d : Log D) :
    (counted l d).1 = OneContext.union l d ∧ (counted l d).2 ≤ 2*D.sig.fams.length := by
  have h := (cost_ok d l).2
  have k : comparisons d l ≤ D.sig.fams.length := by
    cases l with
    | nil => simp [comparisons]
    | push l _ _ _ => exact (cost_ok d l).2
  refine ⟨join_eq l d,?_⟩
  simp only [counted]
  split <;> omega

def adopt (d : Kernel) (T : Table) : Option Kernel := do
  let u ← join T.log d.log
  return {d with
    fams := u.fams, log := u.log
    module := d.module.larger u.left d.log.tabled.table.1.known u.log.tabled.table.1.tidy}

@[csimp] theorem adopt_eq : @Kernel.adopt = @adopt := by
  funext d T
  simp only [adopt,join_eq,Kernel.adopt]

def useAlias (d : Kernel) (k : String) (share : Bool) (f : Family) (a : Alias) : Option Kernel := do
  let d ← if (d.fams.sig.find a.name).isSome then some d else adopt d a.table
  let g ← d.fams.sig.find a.name
  let n : Needs := ⟨a.name,a.args.map (d.explicit ∘ d.view.act),g.shape.indices.take g.params⟩
  let d := {d with needs := d.needs.insert k n}
  guard (d.agrees n g share f)
  return d

theorem alias_eq : @useAlias = @Kernel.alias := by
  unfold useAlias
  rw [← adopt_eq]
  rfl

def fits (d : Kernel) (k : String) (share : Bool) (f : Family) (a : Alias) : Bool :=
  (useAlias d k share ⟨f.indices.map d.view.act,f.rows.map d.view.row⟩ a).isSome

@[csimp] theorem uses_eq : @Kernel.uses = @fits := by
  unfold fits
  rw [alias_eq]
  rfl

/-- Specialize only the non-hole data branch of push. -/
def add (d : Kernel) (k : String) (share : Bool) (f : Family) (known : Option Alias) : Option Kernel := do
  guard (familyScoped k f)
  let place := d.view
  let f : Family := ⟨f.indices.map place.act,f.rows.map place.row⟩
  if let some d := known.bind (useAlias d k share f) then return d
  else
    let (n,g,need) := d.closed k share f
    d.family k g need n

theorem add_eq (d k share f known) : add d k share f known = d.push (.data k share false f known) := by
  simp only [add,alias_eq,Kernel.push,Kernel.pushUsing,Bool.false_eq_true,↓reduceIte]
  cases known.bind (d.alias k share ⟨f.indices.map d.view.act,f.rows.map d.view.row⟩) <;> rfl

def push (d : Surface.Env) (k : String) (share hole : Bool) (f : Family) (known : Option Alias) :
    Option Surface.Env := do
  let i := Made.data k share hole f known
  if hole then d.push i else
    return {toEnv := table d.toEnv i, kernel := ← add d.kernel k share f known, log := (i,d.toEnv,d.kernel)::d.log}

theorem push_eq (d k share hole f known) : push d k share hole f known =
    d.push (.data k share hole f known) := by
  cases hole <;> simp only [push,add_eq,Bool.false_eq_true,↓reduceIte] <;> rfl

def family (d : Surface.Env) (name : String) (data : Bool) (f : Family)
    (hole : Bool) (known : Option Alias) : Except Reason Surface.Env := do
  if (d.families.lookup name).isSome then throw (.said "duplicate family")
  match push d name data hole f known with
  | some e => return e
  | none => throw (if data then .holdsResource else .said "this family is not well formed")

@[csimp] theorem family_eq : @Surface.Env.family = @family := by
  funext d name data f hole known
  simp only [family,Surface.Env.family,push_eq]
  cases d.push (.data name data hole f known) <;> rfl

def link (d p : Kernel) (fills : List (Option String)) (rename : String → String) (act : Expr → Expr) : Option Kernel := do
  let u ← join d.log p.log
  let T := u.log.tabled.table
  let out := d.module.larger u.right d.log.tabled.table.1.known T.1.tidy
  let l ← OneContext.linkAll T.2 out p.module.items (p.module.built.grow u.left p.log.tabled.table.1.known T.1.tidy)
    (fills.map fun k => k.bind (d.level.get? ·))
  let n := p.module.items.length
  let m := l.out.items.length
  let place := fun (level : Nat) => m-1-l.ren.to (n-1-level)
  let old := {d with fams := u.fams, log := u.log, module := l.out}
  -- Oldest first, so that every body is in its place in the later ones.
  let names := (p.level.toList.filter fun (k,_) => p.bodies.contains k).mergeSort fun a b => a.2 ≤ b.2
  return names.foldl (fun d (k,i) => if d.level.contains (rename k) then d else
    let t := act ((p.bodies.get? k).getD (.global k))
    {d with level := d.level.insert (rename k) (place i), bodies := d.bodies.insert (rename k) t}) old


@[csimp] theorem link_eq : @Kernel.link = @link := by
  funext d p fills rename act
  simp only [link,Kernel.link,join_eq]

end Surface.Extension
