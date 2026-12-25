import YutaRun.Eliminate

namespace YutaRun.Direct.Elim
open YutaCore YutaUsage Meaning

variable {d : Decl} {ds : List Decl} {g : List Value} {P : Value → Prop}

/-- Evidence follows the exact code in its installed frame. -/
abbrev Supply (g : List Value) (P : Value → Prop) :=
  (c : Code) → E {v // Runs g c v ∧ P v ∧ live v = true}

def noFields (g : List Value) : Supply g (fun _ => False) :=
  fun _ => .error "unexpected parameter"

structure Installation (d : Decl) (g : List Value) where
  offset : Nat
  found : ∀ j : Tag d, Runs g (.slot (offset + j.val)) (maker d j)

def first (d : Decl) (ds : List Decl) : Installation d (frame (d::ds)) :=
  ⟨0,fun j => by rw [Nat.zero_add]; exact installed d ds j⟩

def Installation.shift (i : Installation d g) (pre : List Value) :
    Installation d (pre ++ g) where
  offset := pre.length + i.offset
  found j := by
    have h := i.found j
    cases h with
    | slot eq l =>
      apply Runs.slot _ l
      rw [Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact eq

def Installation.weaken (i : Installation d (frame ds)) (e : Decl) :
    Installation d (frame (e::ds)) := by
  rw [frame,← List.singleton_append (x := Value.absent),← List.append_assoc]
  exact i.shift _

private def fields (pay : Supply g P) (kid : Supply g (Built d P)) :
    (bs : List Field) → (cs : List Code) →
    E {vs : List Value // Arguments g cs vs ∧ vs.length = bs.length ∧
      (∀ x, (.param,x) ∈ bs.zip vs → P x ∧ live x = true) ∧
      (∀ x, (.child,x) ∈ bs.zip vs → Built d P x)}
  | [],[] => .ok ⟨[],.nil,rfl,by simp,by simp⟩
  | b::bs,c::cs => do
    let rest ← fields pay kid bs cs
    have args := rest.property.1
    have len := rest.property.2.1
    have p := rest.property.2.2.1
    have k := rest.property.2.2.2
    match hb : b with
    | .param =>
      let x ← pay c
      return ⟨x.val::rest.val,.cons x.property.1 x.property.2.2 args,congrArg Nat.succ len,
        by intro y h; simp [hb] at h; rcases h with rfl|h; exact x.property.2; exact p _ h,by simpa [hb] using k⟩
    | .child =>
      let x ← kid c
      return ⟨x.val::rest.val,.cons x.property.1 x.property.2.2 args,congrArg Nat.succ len,
        by simpa [hb] using p,by intro y h; simp [hb] at h; rcases h with rfl|h; exact x.property.2.1; exact k _ h⟩
  | _,_ => .error "wrong number of constructor arguments"

private def spine : Code → List Code → Code × List Code
  | .app f a,cs => spine f (a::cs)
  | c,cs => (c,cs)

private theorem rebuild (c : Code) (cs : List Code) :
    (spine c cs).2.foldl Code.app (spine c cs).1 = cs.foldl Code.app c := by
  induction c generalizing cs with
  | app f a ih _ => exact ih (a::cs)
  | _ => rfl

def derive (i : Installation d g) (pay : Supply g P) : Nat → Supply g (Built d P)
  | 0,_ => .error "constructor depth exhausted"
  | n+1,c => do
    match h : spine c [] with
    | (.slot slot,.absent::cs) =>
      if lo : i.offset ≤ slot then
        if hi : slot - i.offset < d.shape.rows.length then
          let j : Tag d := ⟨slot - i.offset,hi⟩
          let xs ← fields pay (derive i pay n) (row d j) cs
          have built := Built.make (P := P) j xs.val xs.property.2.1
            xs.property.2.2.1 xs.property.2.2.2
          return ⟨_,by
            have op := i.found j
            rw [show i.offset + j.val = slot by dsimp [j]; omega] at op
            have ev := construct op xs.property.1 xs.property.2.1
            have eq := rebuild c []
            rw [h] at eq
            change cs.foldl Code.app (.app (.slot slot) .absent) = c at eq
            rw [eq] at ev
            exact ev,built,built.liveValue⟩
        else throw "constructor outside declaration"
      else throw "wrong declaration"
    | _ => throw "expected a direct constructor spine"

variable {t : Task d ds} {R : Value → Value → Prop}

structure Producer (t : Task d ds) (P : Value → Prop) where
  term : Term (width (d::ds))
  prog : Program (d::ds) term t.selfTy
  value : Value
  runs : Runs (frame (d::ds)) prog.code value
  built : Built d P value

def produce (fuel : Nat) (t : Task d ds) (pay : Supply (frame (d::ds)) P)
    (term : Term (width (d::ds))) : E (Producer t P) := do
  let p ← compile fuel (d::ds) term t.selfTy
  let v ← derive (first d ds) pay fuel p.code
  return ⟨term,p,v.val,v.property.1,v.property.2.1⟩

-- Instantiate the checked motive with the exact source of the producer.
theorem outputFormed (p : Producer t P) (tab : Table t) :
    IsType (scope (d::ds)) (t.output p.term) ∧ Valid (t.output p.term) :=
  ⟨tab.formed.substitute (oneMap p.prog.checked.typed.derives),
   validSub tab.valid (validSingle p.prog.checked.source)⟩

def pipeline (p : Producer t P) (tab : Table t) (n : Nat) : E Value := do
  run tab n (← p.prog.run n)

theorem handoff (p : Producer t P) (c : Certified t P R) :
    ∃ y, R p.value y ∧ Eventually (pipeline p c.table) y := by
  obtain ⟨m,hm⟩ := p.runs.eventually
  obtain ⟨y,post,k,hk⟩ := realizes c.law p.built
  refine ⟨y,post,m+k,fun n hn => ?_⟩
  unfold pipeline Program.run
  rw [hm n (by omega)]
  exact hk n (by omega)

end YutaRun.Direct.Elim
