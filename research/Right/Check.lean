import research.Right.Result

/-! A sufficient check for programs whose bodies are all found in their
own parts. Like Surface.Certify, return evidence, not just a Boolean.
With extra=false we can also test Compared alone. -/
namespace Right.Check
open Surface Surface.Reread
open UK2 (Expr)
open _root_.Param (Sig Declared)
open OneContext.Moves (Ev)
open Meaning (evalAt)

def ReadBoth (extra : Bool) (p : Piece) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) : Prop :=
  ∃ own t r, Views p.mods p.world m own ∧ p.world.defs.lookup f.key = some t ∧
    enter g.pos g.name own b (g.params.map nameOf) f.ty t [] own (startOf p.world) = .ok r ∧
    (extra = true → noFn b = false →
      Direct.route 256 own (startOf p.world) [] (g.params.map nameOf) b f.ty t = true)

def readBoth? (extra : Bool) (p : Piece) (e : FnEntry) (f : FnInfo) (m : String) (g : FnDecl) (b : Syn) :
    Option (Shown (ReadBoth extra p f m g b)) :=
  match q : p.mods.find? (·.name == m) with
  | none => none
  | some mod => match l : p.world.defs.lookup f.key with
    | none => none
    | some t =>
      let own := viewOf p.mods p.world mod e.tps g.law
      match r : enter g.pos g.name own b (g.params.map nameOf) f.ty t [] own (startOf p.world) with
      | .error _ => none
      | .ok y => do
        let ⟨a⟩ ← sure (extra = true → noFn b = false →
          Direct.route 256 own (startOf p.world) [] (g.params.map nameOf) b f.ty t = true)
        some ⟨own,t,y,⟨mod,List.mem_of_find?_eq_some q,eq_of_beq (List.find?_some
          (p := fun n : Module => n.name == m) q),_,_,rfl⟩,l,r,a⟩

structure Checked (extra : Bool) (L : Sig) (srcs : List Module) (ps : List Piece) : Prop where
  declared : Declared L
  closed : L.holes = []
  compared : Compared L (marksOf ps) srcs (Joined ps)
  routed : extra = true → Routed L (marksOf ps) srcs (Joined ps)

/-- Reuse the finite name enumeration and the Ground, Fit and Marked
checks of Reread.certify. Do not assume any property of the builder. -/
def certify? (extra : Bool) (l : Kernel) (ps : List Placing) (srcs : List Module) : Option (Shown (Checked extra l.fams.sig srcs (ps.map (·.piece)))) := do
  let pieces := ps.map (·.piece)
  let L := l.fams.sig
  let ⟨whole⟩ ← sure (l.module.items.all (·.body.isSome) = true)
  have z : l.module.scope.ctx = [] := by rw [l.module.eq]; exact OneContext.wholeCtx (List.all_eq_true.mp whole)
  have D := l.log.tabled.table.1
  have full := l.log.tabled.table.2.closed
  let ⟨here⟩ ← every (P := fun p : Placing => ∀ m v, Views p.mods p.world m v → Here L (marksOf pieces) Plain p.piece.map v (startOf p.world)) ps fun p mem => do
    let v := viewOf p.mods p.world default [] false
    let ⟨G⟩ ← ground? p.own p.holes v p.world.env.kernel fun _ => rfl
    let ⟨_,F⟩ ← fit? p v p.world.env.kernel l z
    let ⟨M⟩ ← marked? pieces p.piece (List.mem_map_of_mem mem) v rfl
    some ⟨fun _ _ ⟨mod,_,_,tps,law,e⟩ => by
      subst e
      exact Ground.here (v := viewOf p.mods p.world mod tps law) (Ground.view G) ⟨F.given,F.alike,F.apart,F.types⟩ D full ⟨M.names,M.same,M.once,M.eq,M.data,M.known⟩ rfl⟩
  let ⟨names⟩ ← every (P := fun p : Piece => ∀ x ∈ fnNames p.mods, (x == "refl") = false ∧ isUpper x = false) pieces fun p _ => every _ fun _ _ => sure _
  let ⟨told⟩ ← every (P := fun p : Piece => ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.world.fns, ∀ f, q.2.state = .done f → named (viewOf p.mods p.world mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body srcs mod.name x = some (m',g) → g.body = some b → ReadBoth extra p f m' g b) pieces fun p _ => every _ fun mod _ =>
    every _ fun x _ => every _ fun (key,e) _ => if n : named (viewOf p.mods p.world mod [] false) x key = true then match st : e.state with
      | .pending | .busy => some ⟨fun _ h => by cases h⟩
      | .done f => match Meaning.body srcs mod.name x with
        | none => some ⟨fun _ _ _ _ _ _ h => by cases h⟩
        | some (m',g) => match r : g.body with
          | none => some ⟨fun _ _ _ _ _ _ h k => by cases h; rw [r] at k; cases k⟩
          | some b => do
            let ⟨t⟩ ← readBoth? extra p e f m' g b
            some ⟨fun _ h _ _ _ _ k l => by cases h; cases k; rw [r] at l; cases l; exact t⟩
      else some ⟨fun _ _ h => (n h).elim⟩
  some ⟨by
    have H : ∀ p ∈ pieces, ∀ m v, Views p.mods p.world m v →
        Here L (marksOf pieces) Plain p.map v (startOf p.world) := by
      intro q mq m v vw
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
      exact here p mp m v vw
    have both : ∀ {θ c m v x f m' g b}, Joined pieces θ c m v → Names v x f →
        Meaning.body srcs m x = some (m',g) → g.body = some b →
        ∃ own t r, Joined pieces θ c m' own ∧ Here L (marksOf pieces) Plain θ own c ∧
          Is L (One θ) Plain t f.ty ∧ Ev (θ.act (.global f.key)) (θ.act t) ∧
          enter g.pos g.name own b (g.params.map nameOf) f.ty t [] own c = .ok r ∧
          (extra = true → noFn b = false → Direct.route 256 own c [] (g.params.map nameOf) b f.ty t = true) := by
      rintro _ _ _ _ x f m' g b ⟨p,mp,rfl,rfl,mod,h,rfl,tps,law,rfl⟩ nm hb db
      have nm' : Names (viewOf p.mods p.world mod [] false) _ _ := nm
      obtain ⟨_,_,key,e,o,mem,st,k⟩ := nm'
      obtain ⟨n,h',i,r⟩ := ownerMem o
      have named' : named (viewOf p.mods p.world mod [] false) x key = true := by
        unfold named
        rw [o]
        dsimp only
        split at k <;> rename_i z
        · rw [ite_eq_left z]; exact beq_iff_eq.mpr k
        · rw [ite_eq_right z]; exact k
      obtain ⟨own,t,y,vo,df,en,rt⟩ := told p mp mod h _ (r ▸ fnNamed h' i) (key,e) mem _ st named' _ _ _ hb db
      have ho := H p mp _ _ vo
      have w : own.w = p.world := by obtain ⟨_,_,_,_,_,rfl⟩ := vo; rfl
      have mem : (key,e) ∈ own.w.fns := w ▸ mem
      have df : own.w.defs.lookup f.key = some t := w ▸ df
      have ag := ho.good.right.defs _ _ df
      refine ⟨own,t,y,⟨p,mp,rfl,rfl,vo⟩,ho,⟨(ho.made.known.defs _ _ df).2,
        (ho.made.known.fns _ _ _ mem st).2,?_⟩,ag,en,rt⟩
      intro η eq
      cases eq
      rw [agreeEv,SigMap.act] at ag
      exact (ho.good.right.fns _ _ _ mem st).even ag
    refine ⟨D,full,⟨?_,?_,?_⟩,?_⟩
    · rintro _ _ _ _ ⟨p,mp,rfl,rfl,vw⟩
      have hv := H p mp _ _ vw
      obtain ⟨_,_,_,_,_,rfl⟩ := vw
      exact ⟨rfl,rfl,hv⟩
    · rintro _ _ _ _ _ _ ⟨p,mp,_,_,_,_,_,_,_,rfl⟩ ⟨_,_,_,_,o,_⟩
      obtain ⟨_,h,i,rfl⟩ := ownerMem o
      exact names p mp _ (fnNamed h i)
    · intro θ c m v x f m' g b vw nm hb db
      obtain ⟨own,t,y,vo,ho,i,ag,en,_⟩ := both vw nm hb db
      exact .inr ⟨θ,c,own,f.ty,t,vo,i.ty,.refl _,i.live,ag,g.pos,g.name,own,y,ho,en⟩
    · intro extra' θ c m v x f m' g b vw nm hb db no
      obtain ⟨own,t,_,vo,_,i,ag,_,rt⟩ := both vw nm hb db
      exact ⟨θ,c,own,f.ty,t,vo,i.type,i.live,.refl _,ag,.inl ⟨256,rt extra' no⟩⟩⟩

def Answer (l : Kernel) (srcs : List Module) (ps : List Piece)
    (n : Nat) (m x : String) (a : Meaning.Val) : Prop :=
  ∃ p ∈ ps, ∃ f : FnInfo,
      (∃ v, Joined ps p.map (startOf p.world) m v ∧ Names v x f) ∧
      ∃ t, entryOf l f.key = some t ∧
      evalAt srcs n m [] (.name {} x []) = some a ∧
      ∀ K, At l.fams.sig (marksOf ps) srcs K a t (p.map.act f.ty)

/-- Return the source value and the theorem for the actual linked entry. -/
def answer? {l : Kernel} {srcs : List Module} {ps : List Piece}
    (h : Checked true l.fams.sig srcs ps) (n : Nat) (m x : String) :
    Option {a : Meaning.Val // Answer l srcs ps n m x a} := do
  let ⟨(p,f),nm⟩ ← meant? ps m x
  let ⟨link⟩ ← entry? l p f
  match ev : evalAt srcs n m [] (.name {} x []) with
  | none => none
  | some a => some ⟨a,by
      obtain ⟨v,vw,nm⟩ := nm
      obtain ⟨q,mq,e,ec,_⟩ := id vw
      obtain ⟨t,h₁,h₂⟩ := link
      refine ⟨q,mq,f,⟨v,by rw [← e,← ec]; exact vw,nm⟩,t,h₁,ev,fun K => ?_⟩
      have a := Right.right h.declared h.closed h.compared (h.routed rfl) vw nm ev K
      rw [SigMap.act] at a
      rw [← e]
      exact a.conv h₂ (.refl _)⟩
#print axioms certify?
#print axioms answer?
end Right.Check
