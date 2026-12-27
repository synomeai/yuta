import Yuta.Surface.CertifiedReading

/-! Recover comparisons from the executable reader. In a single world
no function was skipped on account of an earlier part. -/
namespace Surface.Reread
open UK2 UK3
variable {hs : Hints} {w : World} {ms : List Module}

private theorem passed {α β : Type} {x : Err α} {f : α → Err β} {y}
    (q : (x >>= f) = .ok y) : ∃ r, x = .ok r ∧ f r = .ok y := by
  cases x with
  | error => cases q
  | ok r => exact ⟨r,rfl,q⟩

private def Continues {β : Type} (x : Err (ForInStep β)) := ∀ b, x ≠ .ok (.done b)
private theorem advance {α β} {x : Err α} {f : α → Err (ForInStep β)}
    (h : ∀ a, Continues (f a)) : Continues (x >>= f) := by
  intro b q
  obtain ⟨a,_,r⟩ := passed q
  exact h a b r
private theorem nextStep {β} (x : β) : Continues (pure (.yield x)) := by intro b e; cases e

private theorem visited {α β} {f : α → β → Err (ForInStep β)}
    (next : ∀ a b, Continues (f a b)) {xs : List α} {a : α} (i : a ∈ xs)
    {x y} (q : forIn xs x f = .ok y) : ∃ r z, f a r = .ok z := by
  induction xs generalizing x with
  | nil => cases i
  | cons u us ih =>
    rw [List.forIn_cons] at q
    obtain ⟨z,run,q⟩ := passed q
    cases i with
    | head => exact ⟨_,_,run⟩
    | tail _ i =>
      cases z with
      | done b => exact (next u x b run).elim
      | yield b => exact ih i q

def comparedWorld (w : World) := {w with defs := running w}
def withBodies (w : World) (v : View) :=
  {v with bodies := fun k => (bodiesOf (comparedWorld w))[k]?.bind (·.get)}

theorem everythingSingle {H : Tables} {all : List Module} {b : Built} (single : b.parts = [])
    (written : b.world.written all = .ok ms) (q : everythingWith H all b = .ok ()) :
    compareWith H.linked ms b.world = .ok () := by
  unfold everythingWith at q
  rw [written,single] at q
  obtain ⟨_,eq,q⟩ := passed q
  cases eq
  obtain ⟨_,eq,q⟩ := passed q
  simp only [List.zipIdx_nil,List.forIn_nil] at eq
  cases eq
  obtain ⟨r,run,_⟩ := passed q
  exact run

private theorem declarationEnter {f : FnInfo} {says d : FnDecl} {v own : View} {c y} {b whole}
    (body : d.body = some b) (df : v.w.defs.lookup f.key = some whole)
    (q : declaration hs f says d own v c = .ok y) :
    ∃ u, enter hs d.pos d.name own b (d.params.map Param.name) f.ty
      (if (own.bodies f.key).isSome then .global f.key else whole) [] v c = .ok u := by
  unfold declaration at q
  cases h : says.out with
  | none => rw [h] at q; cases q
  | some out =>
    rw [h] at q
    have q := getAt q
    obtain ⟨_,_,_,q⟩ := runBind.mp q
    obtain ⟨_,_,_,q⟩ := runBind.mp q
    rw [body] at q
    have q := readAt q
    rw [df] at q
    exact ⟨_,q⟩

set_option maxHeartbeats 1600000 in
theorem compareEnter {m : Module} {d : FnDecl} {k e f b whole}
    (q : compareWith hs ms w = .ok ())
    (mod : m ∈ ms) (item : .fn d ∈ m.items) (entry : (k,e) ∈ w.fns)
    (st : e.state = .done f) (key : f.key = k)
    (matchesKey : (k == m.name ++ "." ++ (Item.fn d).name || k.startsWith (m.name ++ "." ++ (Item.fn d).name ++ "[")) = true)
    (body : d.body = some b) (df : (running w).lookup f.key = some whole) :
    let own := withBodies w (viewOf ms (comparedWorld w) m e.tps d.law f.key)
    ∃ v u, v.w = comparedWorld w ∧ v.bodies = own.bodies ∧ v.vars = [] ∧
      enter hs d.pos d.name own b (d.params.map Param.name) f.ty
        (if (own.bodies f.key).isSome then .global f.key else whole) [] v (startOf w) = .ok u := by
  intro own
  unfold compareWith at q
  dsimp only at q
  split at q
  case isFalse => cases q
  obtain ⟨_,outer,_⟩ := passed q
  obtain ⟨_,_,run⟩ := visited (fun _ _ => advance fun _ => nextStep _) mod outer
  obtain ⟨_,items,_⟩ := passed run
  obtain ⟨_,_,r⟩ := visited (by
    intro a _
    cases a <;> dsimp only <;>
      repeat' first | exact nextStep _ | refine advance fun _ => ?_ | split) item items
  dsimp only at r
  split at r
  · contradiction
  clear q outer run items
  obtain ⟨_,fs,_⟩ := passed r
  obtain ⟨_,_,r⟩ := visited (by
    intro a _
    repeat' first | exact nextStep _ | refine advance fun _ => ?_ | split) entry fs
  clear fs
  dsimp only at r
  rw [st] at r
  dsimp only at r
  rw [ite_eq_left matchesKey,ite_eq_left (by simp [key]),ite_eq_right (by simp)] at r
  obtain ⟨_,go,_⟩ := passed r
  split at go
  · rename_i y ok
    split at ok <;> obtain ⟨u,run⟩ := declarationEnter body (whole := whole) df ok
    all_goals
      refine ⟨_,u,?_,?_,?_,run⟩ <;> rfl
  all_goals cases go

open _root_.Param (Sig)
open OneContext.Moves (Ev)

def actualView (ms : List Module) (w : World) (m : Module) (tps : List (String × TRef))
    (law : Bool) (owner : String) :=
  withBodies w (viewOf ms (comparedWorld w) m tps law owner)

def actualViews (ms : List Module) (w : World) (θ : SigMap) : Views₀ :=
  fun η c home v => η = θ ∧ c = startOf w ∧
    ∃ m ∈ ms, m.name = home ∧ ∃ ts law owner, v = actualView ms w m ts law owner

/-- No hypothesis about comparisons, hints or evaluation results. The
remaining obligations are on the placement and static name resolution. -/
structure Prepared (s : Sig) (M : Marks) (ms src : List Module) (w : World) (θ : SigMap) : Prop where
  ground : Here s M Plain θ (actualView ms w default [] false "") (startOf w)
  names : ∀ x ∈ fnNames ms, (x == "refl") = false ∧ isUpper x = false
  keys : ∀ k e f, (k,e) ∈ w.fns → e.state = .done f → f.key = k
  resolve : ∀ {home v x f m' g b}, actualViews ms w θ θ (startOf w) home v → Names v x f →
    Meaning.body src home x = some (m',g) → g.body = some b →
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ g.params.map Param.name ∧ Ends s M g.params.length (θ.act f.ty)) ∨
    ∃ m ∈ ms, m.name = m' ∧ ∃ d : FnDecl, .fn d ∈ m.items ∧ d.body = some b ∧
      d.params.map Param.name = g.params.map Param.name ∧
      (f.key == m.name ++ "." ++ (Item.fn d).name || f.key.startsWith (m.name ++ "." ++ (Item.fn d).name ++ "[")) = true ∧
      ∃ whole, (running w).lookup f.key = some whole

variable {s : Sig} {M : Marks} {θ : SigMap} {src : List Module}

theorem Here.emptyView {v u : View} {c} (h : Here s M Plain θ v c)
    (world : u.w = v.w) (bs : u.bodies = v.bodies) (vars : u.vars = []) : Here s M Plain θ u c := by
  refine ⟨h.made.view world bs (by simp [vars]),h.good.view world bs (by simp [vars]),?_⟩
  obtain ⟨n,a,b,e,d,k⟩ := h.marked
  constructor <;> first | assumption | (rw [world]; assumption)

theorem Prepared.program (h : Prepared s M ms src w θ) (q : compareWith hs ms w = .ok ()) :
    Program s M src (actualViews ms w θ) where
  here := by
    rintro _ _ _ _ ⟨rfl,rfl,m,_,_,ts,l,o,rfl⟩
    exact ⟨rfl,h.ground.emptyView rfl rfl rfl⟩
  names := by
    rintro _ _ _ _ x f ⟨rfl,rfl,m,i,_,ts,l,o,rfl⟩ ⟨_,_,_,_,own,_⟩
    obtain ⟨_,a,b,e⟩ := ownerMem own
    exact h.names _ (fnNamed a b e)
  told := by
    rintro η c home v x f m' g b vw nm hb db
    obtain ⟨rfl,rfl,vw⟩ := vw
    rcases h.resolve ⟨rfl,rfl,vw⟩ nm hb db with proof | ⟨m,mem,home',d,item,body,params,matchKey,whole,df⟩
    · exact .inl proof
    obtain ⟨mod,_,_,ts,l,o,rfl⟩ := vw
    obtain ⟨_,_,k,e,_,entry,st,_⟩ := nm
    have key := h.keys k e f entry st
    subst k
    let own := actualView ms w m e.tps d.law f.key
    obtain ⟨u,y,world,bs,vars,run⟩ := compareEnter q mem item entry st rfl matchKey body df
    have H : Here s M Plain η own (startOf w) := h.ground.emptyView rfl rfl rfl
    have Hu : Here s M Plain η u (startOf w) := H.emptyView world bs vars
    rw [params] at run
    refine .inr ⟨η,startOf w,own,f.ty,_,⟨rfl,rfl,m,mem,home',_,_,_,rfl⟩,
      ⟨(H.made.known.fns _ _ _ entry st).2,fun _ eq => by cases eq; exact (H.good.right.fns _ _ _ entry st).ty⟩,
      .refl _,?_,?_,hs,d.pos,d.name,u,y,Hu,run⟩
    · split
      · exact (H.made.known.fns _ _ _ entry st).1
      · exact (H.made.known.defs _ _ df).2
    · split
      · exact .refl _
      · exact H.good.right.defs _ _ df

/-- In a single world the executable comparison suffices given the
placement and resolution facts. The kernel log supplies both declaration
and closure. The table is arbitrary, even when build chose another one. -/
theorem answerOfEverything (H : Tables) {all : List Module} {b : Built}
    (single : b.parts = []) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) :
    let ps := wholeOf ms b.world
    let pieces := ps.map Placing.piece
    let srcs := Placing.sources ms ps
    Prepared b.world.env.kernel.fams.sig (marksOf pieces) ms srcs b.world
      (placing ms b.world b.world.env.kernel {}).piece.map →
    ∀ {m x r p ts N val}, meant? pieces m x = some r →
      Meaning.evalAt srcs N m [] (.name p x ts) = some val →
      ∀ K, At b.world.env.kernel.fams.sig (marksOf pieces) srcs K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  intro ps pieces srcs pre m x r p ts N val _ ev K
  have prog := pre.program (everythingSingle single written ok)
  obtain ⟨v,⟨piece,i,eq,_,mod,mem,name,tps,law,owner,rfl⟩,nm⟩ := r.property
  change piece ∈ [(placing ms b.world b.world.env.kernel {}).piece] at i
  obtain rfl := List.mem_singleton.mp i
  rw [eq]
  have log := b.world.env.kernel.log.tabled.table
  have j := prog.right log.1 log.2.closed
    (v := actualView ms b.world mod tps law owner) (m := m) (x := x) (f := r.val.2)
    ⟨rfl,rfl,mod,mem,name,tps,law,owner,rfl⟩ nm ev K
  rw [SigMap.act] at j
  exact j

#print axioms answerOfEverything
#print axioms everythingSingle
#print axioms compareEnter
#print axioms Prepared.program
end Surface.Reread
