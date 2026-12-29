import Yuta.Surface.ComparedEntry
import Yuta.Surface.Spellings

/-! The linked world and each part have a common interface. The record
keeps the selection used by compareWith. No hint comes from this record. -/
namespace Surface.Reread
attribute [local csimp] UK2.Shared.comparison_eq
open UK2 UK3
open _root_.Param (Sig)
open OneContext.Moves (Ev)

structure Site where
  mods : List Module
  w : World
  rules : Reading
  own : Terms
  holes : List Expr
  fill : Terms
  values : List String
  defs : List (String × Expr)
  correct : defs = running w

def site (ms : List Module) (w : World) (l : Kernel) (ρ : Renaming) (r : Reading) : Site :=
  let p := placing ms w l ρ
  ⟨ms,w,r,p.own,p.holes,p.fill,p.values,running w,rfl⟩

def Site.placement (q : Site) : Placing :=
  ⟨q.mods,comparedWorld q.w,q.own,q.holes,q.fill,q.values⟩
private def cachedPlacement (q : Site) : Placing :=
  ⟨q.mods,{q.w with defs := q.defs},q.own,q.holes,q.fill,q.values⟩

@[csimp] private theorem placement_eq : @Site.placement = @cachedPlacement := by
  funext q
  unfold cachedPlacement
  rw [q.correct]
  rfl

def Site.map (q : Site) := after (q.fill.map id) (q.own.map ("?" ++ ·))
def Site.ran (q : Site) := ∃ hs, compareWith hs q.mods q.w none q.rules = .ok ()

namespace Worlds
def pieces (qs : List Site) := qs.map (·.placement.piece)
def Base (l : Kernel) (qs : List Site) (q : Site) :=
  Here l.fams.sig (marksOf (pieces qs)) Plain q.map
    (actualView q.mods q.w default [] false "") (startOf q.w)

def views (l : Kernel) (qs : List Site) : Views₀ := fun θ c m v =>
  ∃ q ∈ qs, Base l qs q ∧ actualViews q.mods q.w q.map θ c m v

/-- Bodies are compared before expansion. Each entry only expands names
already justified by its declaration suffix. Transfer the comparison and
scope proofs along this expansion instead of normalizing the expanded DAG. -/
private def SoundDefs (θ : SigMap) (ds : List (String × Expr)) :=
  ∀ k t, ds.lookup k = some t → Plain k ∧ In Plain 0 t ∧ Agree θ (.global k) t

private def definitions? (θ : SigMap) (body : UK3.Names.Bodies)
    (checked : ∀ k i t, body k = some (i,t) → Plain k ∧ In Plain 0 t ∧ Agree θ (.global k) t) :
    (ds : List (String × Expr)) → Option (Shown (SoundDefs θ ds))
  | [] => some ⟨fun _ _ h => by cases h⟩
  | (k,t)::ds => do
    let ⟨tail⟩ ← definitions? θ body checked ds
    let head : Option (Shown (Plain k ∧ In Plain 0 t ∧ Agree θ (.global k) t)) := do
      match e : body k with
      | none => none
      | some (i,u) =>
        let ⟨eq⟩ ← same? (expand ds u) t
        let h := checked k i u e
        some ⟨by
          rw [← eq]
          exact ⟨h.1,expandIn (fun j v q => (tail j v q).2.1) h.2.1,
            h.2.2.trans (expandSame (fun j v q => (tail j v q).2.2) u)⟩⟩
    -- A law made visible by running need not follow the declaration order.
    let ⟨one⟩ ← head <|> (do
      let ⟨a⟩ ← sure (plainB k = true)
      let ⟨b⟩ ← sure (inB 0 t = true)
      let ⟨j⟩ ← even? (θ.glob k) (θ.act t)
      some ⟨plainOf a,inOf _ b,by unfold Agree; rw [SigMap.act]; exact j⟩)
    some ⟨by
      intro x v e
      rw [List.lookup_cons] at e
      split at e
      · rename_i same; cases eq_of_beq same; cases e; exact one
      · exact tail _ _ e⟩

/-- An empty filling acts as the identity, also on very large shared terms. -/
private def identity? (t : Terms) : Option (Shown (t.map id = {})) := do
  let ⟨a⟩ ← sure (t.fams.toList.isEmpty = true)
  let ⟨b⟩ ← sure (t.globs.toList.isEmpty = true)
  some ⟨by
    have hf : (t.map id).fam = ({} : SigMap).fam := by
      funext k
      rcases t.famAt id k with ⟨f,i,_⟩ | e
      · rw [List.isEmpty_iff.mp a] at i; cases i
      · exact e
    have hg : (t.map id).glob = ({} : SigMap).glob := by
      funext k
      rcases t.globAt id k with ⟨f,i,_⟩ | e
      · rw [List.isEmpty_iff.mp b] at i; cases i
      · exact e
    change SigMap.mk (t.map id).fam (t.map id).glob = _
    rw [hf,hg]⟩

/-- For a completed site use the kernel's existing closed judgment directly.
For a site with parameters use that judgment under the closing substitution. -/
private def members? (l d : Kernel) (p : Placing) {σ}
    (table : ∀ k f, d.fams.sig.find k = some f → stillDecl f = true)
    (gn : Given d.fams.sig l.fams.sig d.module.scope.ctx p.holes p.filling σ) :
    Option (Shown (∀ k e f, (k,e) ∈ p.world.fns → e.state = .done f →
      (Plain f.key ∧ In Plain 0 f.ty) ∧
      OneContext.Moves.El l.fams.sig.fams (p.filling.act (p.ground.glob f.key))
        (p.filling.act (p.ground.act f.ty)))) := do
  let trivial? : Option (Shown (d.module.scope.ctx = [] ∧ p.filling = {})) := do
    let ⟨z⟩ ← sure (d.module.scope.ctx.isEmpty = true)
    let ⟨id⟩ ← identity? p.fill
    some ⟨List.isEmpty_iff.mp z,id⟩
  have log := l.log.tabled.table
  let ⟨all⟩ ← every (P := fun q : String × FnEntry => ∀ f, q.2.state = .done f →
      (Plain f.key ∧ In Plain 0 f.ty) ∧
      OneContext.Moves.El l.fams.sig.fams (p.filling.act (p.ground.glob f.key))
        (p.filling.act (p.ground.act f.ty))) p.world.fns fun q _ => do
    match st : q.2.state with
    | .pending | .busy => some ⟨fun _ h => by cases st.symm.trans h⟩
    | .done f =>
      let ⟨key⟩ ← sure (plainB f.key = true)
      let ⟨ty⟩ ← sure (inB 0 f.ty = true)
      let ⟨valid⟩ ← (show Option (Shown (OneContext.Moves.El l.fams.sig.fams
          (p.filling.act (p.ground.glob f.key)) (p.filling.act (p.ground.act f.ty)))) from do
        match trivial? with
        | some ⟨z,id⟩ =>
          let ⟨pair,typed,_⟩ ← cell? d f.key
          let ⟨term⟩ ← even? pair.1 (p.ground.glob f.key)
          let ⟨type⟩ ← even? pair.2 (p.ground.act f.ty)
          some ⟨by
            have h := gn.grow typed
            rw [z] at h
            rw [id,SigMap.actId,SigMap.actId]
            exact ((OneContext.Moves.El.of log.1 log.2.closed h).conv type).even term⟩
        | none =>
          let ⟨h⟩ ← placedMember? d p table f <|> member? d p.holes f.key (p.ground.glob f.key) (p.ground.act f.ty)
          some ⟨h.given gn log.1 log.2.closed⟩)
      some ⟨fun _ e => by cases st.symm.trans e; exact ⟨⟨plainOf key,inOf _ ty⟩,valid⟩⟩
  some ⟨fun _ _ f i h => all _ i f h⟩

def baseVia (test : {f : BodyTable.Test // f = BodyTable.plain}) (l : Kernel) (qs : List Site)
    (marks : {f // f = marked? (pieces qs)}) (q : Site) (mem : q ∈ qs) :
    Option (Shown (Base l qs q)) := do
  let ms := q.mods
  let w := q.w
  let p := q.placement
  let v := viewOf ms p.world default [] false
  let v₀ := {v with w := {v.w with defs := [], bySource := ⟨_,rfl⟩, fns := []}}
  let θ := p.piece.map
  let ⟨whole⟩ ← sure (l.module.items.all (·.body.isSome) = true)
  have z : l.module.scope.ctx = [] := by rw [l.module.eq]; exact OneContext.wholeCtx (List.all_eq_true.mp whole)
  let ⟨G⟩ ← ground? p.own p.holes v₀ w.env.kernel fun _ => rfl
  let ⟨_,F⟩ ← fitAddresses? p v₀ w.env.kernel l z
  let ⟨members⟩ ← members? l w.env.kernel p G.table F.given
  let ⟨M⟩ ← marks.val p.piece (List.mem_map_of_mem mem) v rfl
  let bs := bodiesVia test.val (comparedWorld w)
  have bsEq : bs = bodiesOf (comparedWorld w) := by
    unfold bs; rw [test.property]; rfl
  let ⟨names⟩ ← every (P := fun pair : String × Thunk (Option (Nat × Expr)) =>
      ∀ i t, pair.2.get = some (i,t) → Plain pair.1 ∧ In Plain 0 t ∧ Agree θ (.global pair.1) t)
    bs.toList fun (key,value) _ => do
      match e : value.get with
      | none => some ⟨fun _ _ q => by dsimp only at q; rw [e] at q; cases q⟩
      | some (_,t) =>
        let ⟨a⟩ ← sure (plainB key = true)
        let ⟨b⟩ ← sure (inB 0 t = true)
        -- A comparison already true before filling the holes stays true.
        -- Only a comparison that needs a filler has to expand it.
        let ⟨j⟩ ← (show Option (Shown (Agree θ (.global key) t)) from do
          match level? (p.ground.glob key) (p.ground.act t) with
          | some ⟨pre⟩ =>
            some ⟨by
              change Agree (after p.filling p.ground) _ _
              unfold Agree
              rw [actAfter (θ := p.ground) F.given.fills G.bare,actAfter (θ := p.ground) F.given.fills G.bare]
              exact (by rw [SigMap.act]; exact pre : Level (p.ground.act (.global key))
                (p.ground.act t)).act F.given.fills.steady⟩
          | none =>
            let ⟨post⟩ ← even? (θ.glob key) (θ.act t)
            some ⟨by unfold Agree; rw [SigMap.act]; exact post⟩)
        some ⟨fun _ _ q => by dsimp only at q; rw [e] at q; cases q; exact ⟨plainOf a,inOf _ b,j⟩⟩
  have fact : ∀ k i t, (actualView ms w default [] false "").bodies k = some (i,t) →
        Plain k ∧ In Plain 0 t ∧ Agree θ (.global k) t := by
      intro k i t q
      change (bodiesOf (comparedWorld w))[k]?.bind (·.get) = _ at q
      rw [← bsEq] at q
      obtain ⟨r,found,ok⟩ := Option.bind_eq_some_iff.mp q
      exact names _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found) _ _ ok
  let ⟨defs⟩ ← definitions? θ (fun k => bs[k]?.bind (·.get)) (by rw [bsEq]; exact fact) q.defs
  some ⟨by
    rw [q.correct] at defs
    have log := l.log.tabled.table
    have H := Ground.here G F log.1 log.2.closed
      (M := marksOf (pieces qs)) ⟨M.names,M.same,M.once,M.eq,M.data,M.known⟩ rfl
    obtain ⟨⟨⟨_,_,b,c,d,e,f,g,_⟩,i,j,k,u,o,r,y⟩,⟨⟨old,_,B,C,_⟩,E,J,K⟩,mk⟩ := H
    exact ⟨⟨⟨fun key n t q => ⟨(fact _ _ _ q).1,(fact _ _ _ q).2.1⟩,fun k t e => ⟨(defs k t e).1,(defs k t e).2.1⟩,b,c,d,e,f,g,fun k e f m h => (members k e f m h).1⟩,i,j,k,u,o,r,y⟩,
      ⟨⟨⟨old.closed,fun key n t q => (fact _ _ _ q).2.2⟩,fun k t e => (defs k t e).2.2,fun key n f q => by
        obtain ⟨g,s⟩ := B key n f q
        exact ⟨g,s.found,s.front,s.size,s.rows,s.indices⟩,C,fun k e f m h => by
        change OneContext.Moves.El _ _ ((after p.filling p.ground).act _)
        rw [actAfter (θ := p.ground) F.given.fills G.bare]
        exact (members k e f m h).2⟩,E,J,K⟩,
      ⟨mk.names,mk.same,mk.once,mk.eq,mk.data,mk.known⟩⟩⟩


def base? (test : {f : BodyTable.Test // f = BodyTable.plain}) (l : Kernel) (qs : List Site) :=
  baseVia test l qs ⟨_,rfl⟩

@[noinline] private def shared (ps : List Piece) : {f // f = marked? ps} :=
  let t := ConstructorIndex.prepare ps
  ⟨markedVia ps t,markedVia_eq ps t⟩

/-- The key that was compared can differ from the key in the caller.
In particular a recorded declaration must have a real comparison somewhere. -/
def Located (l : Kernel) (qs : List Site) (p : Site) (f : FnInfo)
    (home : String) (g : FnDecl) (b : Syn) : Prop :=
  (∃ pos, b = .name pos "refl" [] ∧ "refl" ∉ g.params.map Param.name ∧
    Ends l.fams.sig (marksOf (pieces qs)) g.params.length (p.map.act f.ty)) ∨
  ∃ q ∈ qs, Base l qs q ∧ ∃ m ∈ q.mods, m.name = home ∧ q.rules.of.any (!·.contains m.name) = false ∧
    ∃ d : FnDecl, .fn d ∈ m.items ∧ d.body = some b ∧
    d.params.map Param.name = g.params.map Param.name ∧
    ∃ k e f' whole, (k,e) ∈ q.w.fns ∧ e.state = .done f' ∧ f'.key = k ∧
      (k == m.name ++ "." ++ d.name || k.startsWith (m.name ++ "." ++ d.name ++ "[")) = true ∧
      q.rules.done.contains k = false ∧ (running q.w).lookup f'.key = some whole ∧
      Ev (p.map.glob f.key) (q.map.glob f'.key) ∧ Ev (p.map.act f.ty) (q.map.act f'.ty)

structure Valid (l : Kernel) (qs : List Site) (src : List Module) : Prop where
  names : ∀ p ∈ qs, ∀ x ∈ fnNames p.mods, (x == "refl") = false ∧ isUpper x = false
  resolve : ∀ p ∈ qs, ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.w.fns,
    ∀ f, q.2.state = .done f → named (viewOf p.mods p.w mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body src mod.name x = some (m',g) → g.body = some b →
        Located l qs p f m' g b

variable {l : Kernel} {qs : List Site} {src : List Module}

theorem Valid.exported (h : Valid l qs src) (ran : ∀ q ∈ qs, q.ran)
    {p : Site} (i : p ∈ qs) {θ c home v x f m' g b}
    (vw : actualViews p.mods p.w p.map θ c home v) (nm : Names v x f)
    (hb : Meaning.body src home x = some (m',g)) (db : g.body = some b) :
    EntryFor l.fams.sig (marksOf (pieces qs)) src (views l qs) θ f m' g b := by
    obtain ⟨rfl,rfl,mod,mem,rfl,ts,a,o,rfl⟩ := vw
    have nm' : Names (viewOf p.mods p.w mod [] false) x f := nm
    obtain ⟨_,_,key,e,own,entry,st,k⟩ := nm'
    obtain ⟨_,j,it,r⟩ := ownerMem own
    have which : named (viewOf p.mods p.w mod [] false) x key = true := by
      unfold named
      rw [own]
      dsimp only
      split at k <;> rename_i z
      · rw [ite_eq_left z]; exact beq_iff_eq.mpr k
      · rw [ite_eq_right z]; exact k
    rcases h.resolve p i mod mem _ (fnNamed j it r) (key,e) entry f st which _ _ _ hb db with
      proof | ⟨q,iq,base,m,im,eq,allowed,d,item,body,params,k',e',f',whole,entry',st',key',matchKey,skip,df,eg,et⟩
    · exact .inl proof
    obtain ⟨hs,ok⟩ := ran _ iq
    obtain ⟨u,y,world,bs,vars,run⟩ := compareEnterAt ok allowed skip im item entry' st' key' matchKey body df
    let own' := actualView q.mods q.w m e'.tps d.law f'.key
    have H : Here l.fams.sig (marksOf (pieces qs)) Plain q.map own' (startOf q.w) :=
      base.emptyView rfl rfl rfl
    have Hu : Here l.fams.sig (marksOf (pieces qs)) Plain q.map u (startOf q.w) := H.emptyView world bs vars
    rw [params] at run
    refine .inr ⟨q.map,startOf q.w,own',f'.ty,_,⟨q,iq,base,rfl,rfl,m,im,eq,_,_,_,rfl⟩,
      ⟨(H.made.known.fns _ _ _ entry' st').2,fun _ e => by cases e; exact (H.good.right.fns _ _ _ entry' st').ty⟩,
      et,?_,?_,hs,d.pos,d.name,u,y,Hu,run⟩
    · split
      · exact (H.made.known.fns _ _ _ entry' st').1
      · exact (H.made.known.defs _ _ df).2
    · have global : Ev (p.map.act (.global f.key)) (q.map.act (.global f'.key)) := by
        rw [SigMap.act,SigMap.act]; exact eg
      split
      · exact global
      · exact global.trans (H.good.right.defs _ _ df)


theorem Valid.program (h : Valid l qs src) (ran : ∀ q ∈ qs, q.ran) :
    Program l.fams.sig (marksOf (pieces qs)) src (views l qs) where
  here := by
    rintro _ _ _ _ ⟨p,i,base,rfl,rfl,m,_,_,ts,a,o,rfl⟩
    exact ⟨rfl,base.emptyView rfl rfl rfl⟩
  names := by
    rintro _ _ _ _ x f ⟨p,i,_,rfl,rfl,m,_,_,ts,a,o,rfl⟩ ⟨_,_,_,_,own,_⟩
    obtain ⟨_,a,b,e⟩ := ownerMem own
    exact h.names p i _ (fnNamed a b e)
  told := fun ⟨_,i,_,vw⟩ nm hb db => h.exported ran i vw nm hb db

private def sources (p : Site) :=
  p.mods.attach.map fun m =>
    (⟨m,(Index.groups (fun i => i.val.name) m.val.items.attach).get⟩ :
      (m : {m // m ∈ p.mods}) × (String → List {i // i ∈ m.val.items}))

/-- 一つの検査場所につき一度だけ、原文、実体、展開後の定義を引く表を作る。 -/
private structure Catalogue (p : Site) where
  mods : List ((m : {m // m ∈ p.mods}) × (String → List {i // i ∈ m.val.items}))
  entries : Index.Search (List {x // x ∈ p.w.fns})
  defs : Index.Search (Option Expr)
  correct : ∀ k, defs.get k = p.defs.lookup k

private def catalogue (p : Site) : Catalogue p :=
  ⟨sources p,Index.instances (fun x => x.val.1) p.w.fns.attach,
    Index.lookup p.defs,Index.lookup_eq _⟩

/-- Check the initial context once, and only for sites that supply a body. -/
private abbrev Destination (l : Kernel) (qs : List Site) :=
  (q : {q // q ∈ qs}) × Thunk (Option (Shown (Base l qs q.val))) × Catalogue q.val

private def first? {α : Type} {P : Prop} : (xs : List α) →
    (∀ a ∈ xs, Option (Shown P)) → Option (Shown P)
  | [],_ => none
  | x::xs,test => match test x (.head _) with
    | some h => some h
    | none => first? xs fun a i => test a (.tail _ i)


/-- Keep the original callback throughout the search. Passing a restriction
of the previous callback would add one function application at every miss. -/
def seek {α : Type} {β : Type} {all : List α} (test : ∀ a ∈ all, Option β) :
    (xs : List α) → xs ⊆ all → Option β
  | [],_ => none
  | a::xs,h => match test a (h (.head _)) with
    | some v => some v
    | none => seek test xs (fun _ i => h (.tail _ i))

def direct {α : Type} {P : Prop} (xs : List α) (test : ∀ a ∈ xs, Option (Shown P)) :=
  seek test xs (List.Subset.refl _)

@[csimp] theorem first_eq : @first? = @direct := by
  have go {α : Type} {P : Prop} {all : List α} (test : ∀ a ∈ all, Option (Shown P))
      (xs : List α) (h : xs ⊆ all) : first? xs (fun a i => test a (h i)) = seek test xs h := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [first?, seek]
      cases test a (h (.head _))
      · exact ih (fun _ i => h (.tail _ i))
      · rfl
  funext α P xs test
  exact go test xs (List.Subset.refl _)

/-- The identity filling still handles unknown *families* using `after`.
Only its action on an already placed global is free. -/
private def mapped (p : Site) : {θ : SigMap // θ = p.map} :=
  match identity? p.fill with
  | none => ⟨p.map,rfl⟩
  | some ⟨idEq⟩ =>
    let own := p.own.map ("?" ++ ·)
    ⟨{p.map with glob := own.glob},by
      have h : p.map.glob = own.glob := by
        funext k
        change (p.fill.map id).act (own.glob k) = own.glob k
        rw [idEq,SigMap.actId]
      rw [← h]⟩

private def locate? (l : Kernel) (qs : List Site) (dest : List (Destination l qs)) (p : Site) (f : FnInfo)
    (home : String) (g : FnDecl) (b : Syn) : Option (Shown (Located l qs p f home g b)) := do
  match zb : b with
  | .name pos x ts =>
    if z : (x = "refl" ∧ ts.isEmpty = true) ∧ "refl" ∉ g.params.map Param.name ∧
        proofAt (eqsOf (pieces qs)) p.map g.params.length f.ty = true then
      return ⟨.inl ⟨pos,by simp [zb,z.1.1,List.isEmpty_iff.mp z.1.2],z.2.1,endsOf eqsMark ((proofAt_eq ..).symm.trans z.2.2)⟩⟩
  | _ => pure ()
  first? dest fun ⟨⟨q,iq⟩,initial,cat⟩ _ => first? cat.mods fun ⟨⟨m,im⟩,items⟩ _ => do
    let ⟨homeEq⟩ ← same? m.name home
    let ⟨allow⟩ ← sure (q.rules.of.any (!·.contains m.name) = false)
    first? (items g.name) fun ⟨it,i⟩ _ => do
      match ie : it with
      | .data .. | .use .. => none
      | .fn d =>
        guard (d.name == g.name)
        let ⟨params⟩ ← same? (d.params.map Param.name) (g.params.map Param.name)
        match db : d.body with
        | none => none
        | some t =>
          let ⟨eq⟩ ← sure (SourceEq.syn t b = true)
          let base := m.name ++ "." ++ d.name
          first? (cat.entries.get base) fun ⟨(k,e),entry⟩ _ => do
            let ⟨key⟩ ← sure ((k == base || k.startsWith (base ++ "[")) = true)
            let ⟨skip⟩ ← sure (q.rules.done.contains k = false)
            match st : e.state with
            | .busy | .pending => none
            | .done f' =>
              let ⟨same⟩ ← same? f'.key k
              match df : cat.defs.get f'.key with
              | none => none
              | some whole =>
                let ⟨π,hπ⟩ := mapped p
                let ⟨τ,hτ⟩ := mapped q
                let ⟨et⟩ ← even? (π.act f.ty) (τ.act f'.ty)
                let ⟨eg⟩ ← even? (π.glob f.key) (τ.glob f'.key)
                let ⟨baseOK⟩ ← initial.get
                some ⟨.inr ⟨q,iq,baseOK,m,im,homeEq,allow,d,ie ▸ i,db.trans (congrArg some ((SourceEq.syn_eq _ _).mp eq)),
                  params,k,e,f',whole,entry,st,same,key,skip,by rw [← q.correct,← cat.correct]; exact df,by rw [← hπ,← hτ]; exact eg,by rw [← hπ,← hτ]; exact et⟩⟩

/-- In the common case the entry belongs to this very site. The two
terms and types are identical, so their expanded syntax need not be
allocated and compared at every reference to the same declaration. -/
private def localEntry? (l : Kernel) (qs : List Site) (p : Site)
    (cat : Catalogue p) (ip : p ∈ qs)
    (initial : Thunk (Option (Shown (Base l qs p)))) (k : String) (e : FnEntry)
    (entry : (k,e) ∈ p.w.fns) (f : FnInfo) (st : e.state = .done f)
    (home : String) (g : FnDecl) (b : Syn) : Option (Shown (Located l qs p f home g b)) := do
  let ⟨same⟩ ← same? f.key k
  let ⟨skip⟩ ← sure (p.rules.done.contains k = false)
  match df : cat.defs.get f.key with
  | none => none
  | some whole =>
    first? cat.mods fun ⟨⟨m,im⟩,items⟩ _ => do
      let ⟨homeEq⟩ ← same? m.name home
      let ⟨allow⟩ ← sure (p.rules.of.any (!·.contains m.name) = false)
      first? (items g.name) fun ⟨it,i⟩ _ => do
        match ie : it with
        | .data .. | .use .. => none
        | .fn d =>
          guard (d.name == g.name)
          let base := m.name ++ "." ++ d.name
          let ⟨key⟩ ← sure ((k == base || k.startsWith (base ++ "[")) = true)
          let ⟨params⟩ ← same? (d.params.map Param.name) (g.params.map Param.name)
          match db : d.body with
          | none => none
          | some t =>
            let ⟨eq⟩ ← sure (SourceEq.syn t b = true)
            let ⟨baseOK⟩ ← initial.get
            some ⟨.inr ⟨p,ip,baseOK,m,im,homeEq,allow,d,ie ▸ i,db.trans (congrArg some ((SourceEq.syn_eq _ _).mp eq)),
              params,k,e,f,whole,entry,st,same,key,skip,by rw [← p.correct,← cat.correct]; exact df,.refl _,.refl _⟩⟩

/-- Collect the actual lookups once. A qualified and an unqualified
reference often require exactly the same comparison. -/
private structure Need where
  base : String
  generic : Bool
  home : String
  decl : FnDecl
  body : Syn

private def Need.selects (n : Need) (k : String) :=
  if n.generic then k.startsWith (n.base ++ "[") else k == n.base

/-- Resolve the module names once for all the spellings tried in this view.
Missing modules contribute no candidate. -/
def choices (v : View) :=
  v.mods.map fun m => v.all.find? (·.name == m)

def owners (mods : List (Option Module)) (x : String) : Option (String × FnDecl) :=
  mods.findSome? fun o => o.bind fun m =>
    match itemOf m x with
    | some (.fn d) => some (m.name,d)
    | _ => none

theorem owners_eq (v) : owners (choices v) = ownerOf v := by
  funext x
  simp only [owners,choices,ownerOf]
  induction v.mods with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons,List.findSome?_cons,ih]
    cases h : v.all.find? (·.name == m) with
    | none => rfl
    | some a =>
      have e := List.find?_some h
      have e : a.name = m := eq_of_beq e
      simp only [Option.bind_some, e]
      rfl

/-- One search in all per visible name, then at most one item lookup
per visible module and spelling. Count probes, excluding item lookup. -/
def probes (v : View) (names : List String) :=
  let get := owners (choices v)
  (names.map get, v.mods.length*v.all.length + names.length*(choices v).length)

theorem probes_ok (v names) :
    (probes v names).1 = names.map (ownerOf v) ∧
    (probes v names).2 ≤ v.mods.length*(v.all.length+names.length) := by
  simp only [probes,owners_eq]
  simp [choices,Nat.mul_add,Nat.mul_comm]

@[noinline] private def lookTable (o : Option Module) : Index.Search (Option (String × FnDecl)) :=
  match o with
     | none => ⟨fun _ => none⟩
     | some m =>
       let get := Index.items m
       ⟨fun x => match get.get x with
         | some (.fn d) => some (m.name,d)
         | _ => none⟩

@[noinline] private def indexed (mods : List (Option Module)) : Index.Search (Option (String × FnDecl)) :=
  ⟨
     let fs := mods.map lookTable
     fun x => fs.findSome? (·.get x)⟩

private theorem indexed_eq (mods) : (indexed mods).get = owners mods := by
  funext x
  simp only [indexed,Index.search,List.findSome?_map,Function.comp_def,owners]
  congr 1
  funext m
  cases m <;> simp [lookTable,Index.search,Index.items_eq]

@[noinline] private def byKey (ns : List Need) : Index.Search (List Need) :=
  if ns.any Need.generic then ⟨fun k => ns.filter (·.selects k)⟩
  else Index.groups Need.base ns

private theorem byKey_eq (ns k) : (byKey ns).get k = ns.filter (·.selects k) := by
  unfold byKey
  split
  · rfl
  · rename_i h
    rw [Index.groups_eq]
    apply List.filter_congr
    intro n i
    have g : n.generic = false := by
      cases e : n.generic with
      | false => rfl
      | true => exact False.elim (h (List.any_eq_true.mpr ⟨n,i,e⟩))
    simp only [Need.selects,g,Bool.false_eq_true,ite_false]
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact eq_comm

/-- The spellings that can pass an item lookup, including qualified names. -/
private def spellings (mods : List (Option Module)) :=
  mods.flatMap fun o => o.toList.flatMap fun m =>
    m.items.flatMap fun i => [i.name, m.name ++ "." ++ i.name]

private theorem spelling {mods x y} (h : owners mods x = some y) : x ∈ spellings mods := by
  obtain ⟨o,ho,he⟩ := List.exists_of_findSome?_eq_some h
  cases o with
  | none => cases he
  | some m =>
    simp only [Option.bind_some] at he
    split at he
    · rename_i d hd
      have e := List.find?_some hd
      simp only [Bool.and_eq_true] at e
      have eq := eq_of_beq e.2
      refine List.mem_flatMap.mpr ⟨some m,ho,List.mem_flatMap.mpr ⟨m,by simp,?_⟩⟩
      refine List.mem_flatMap.mpr ⟨.fn d,List.mem_of_find?_eq_some hd,?_⟩
      simp only [eq,List.mem_cons,List.not_mem_nil,or_false]
      exact bare_or _ _
    · cases he

@[noinline] private def screened (mods : List (Option Module)) : Index.Search (Option (String × FnDecl)) :=
  let get := indexed mods
  let keys := Names.counts (spellings mods)
  ⟨fun x => if keys.contains x then get.get x else none⟩

private theorem screened_eq (mods) : (screened mods).get = (indexed mods).get := by
  funext x
  simp only [screened,Index.search,indexed_eq]
  split
  · rfl
  · rename_i h
    cases e : owners mods x with
    | none => rfl
    | some y => exact False.elim (h (Std.HashMap.contains_iff_mem.mpr ((Names.mem_counts ..).mpr (spelling e))))

private def selectOwners (many : Bool) (mods : List (Option Module)) :=
  if many then screened mods else indexed mods

theorem selectOwners_eq (many mods) : (selectOwners many mods).get = owners mods := by
  unfold selectOwners
  split <;> simp only [screened_eq,indexed_eq]

private def collect (src : List Module) (p : Site) (names : List String) : List Need :=
  let many := names.length > 64 && p.mods.length > 8
  p.mods.flatMap fun m =>
    let v := viewOf p.mods p.w m [] false
    let get := selectOwners many (choices v)
    let readBody := Index.bodies src m.name
    names.filterMap fun x => do
      let (owner,d) ← get.get x
      let (home,g) ← readBody.get x
      let b ← g.body
      return ⟨baseOf v owner d,!d.tparams.isEmpty,home,g,b⟩

private def sparse (src : List Module) (p : Site) (names : List String) : List Need :=
  if names.length > 64 && p.mods.length > 8 then
    let idx := Index.positions names
    p.mods.flatMap fun m =>
      let v := viewOf p.mods p.w m [] false
      let mods := choices v
      let get := selectOwners true mods
      let readBody := Index.bodies src m.name
      (idx.find (spellings mods)).filterMap fun x => do
        let (owner,d) ← get.get x
        let (home,g) ← readBody.get x
        let b ← g.body
        return ⟨baseOf v owner d,!d.tparams.isEmpty,home,g,b⟩
  else collect src p names

@[csimp] theorem collect_eq : @collect = @sparse := by
  funext src p names
  unfold sparse
  split
  · rename_i h
    simp only [collect,h]
    congr 1
    funext m
    symm
    apply Index.positions_eq
    intro x y e
    rw [selectOwners_eq] at e
    cases a : owners (choices (viewOf p.mods p.w m [] false)) x with
    | none => simp [a] at e
    | some t => exact spelling a
  · rfl

private def requests (src : List Module) (p : Site) := collect src p (fnNames p.mods)

private def needed (src : List Module) (p : Site) :=
  let names := fnNames p.mods
  if names.isEmpty then [] else collect src p names

private theorem needed_eq (src p) : needed src p = requests src p := by
  simp only [needed]
  split
  · rename_i h
    simp [requests,collect,List.isEmpty_iff.mp h]
  · rfl

private theorem requested {src : List Module} {p : Site} {mod x k home g b}
    (im : mod ∈ p.mods) (ix : x ∈ fnNames p.mods)
    (h : named (viewOf p.mods p.w mod [] false) x k = true)
    (mb : Meaning.body src mod.name x = some (home,g)) (db : g.body = some b) :
    ∃ n ∈ requests src p, n.selects k = true ∧ n.home = home ∧ n.decl = g ∧ n.body = b := by
  unfold named at h
  split at h
  · rename_i owner d o
    refine ⟨⟨baseOf (viewOf p.mods p.w mod [] false) owner d,!d.tparams.isEmpty,home,g,b⟩,
      List.mem_flatMap.mpr ⟨mod,im,List.mem_filterMap.mpr ⟨x,ix,?_⟩⟩,?_,rfl,rfl,rfl⟩
    · simp [selectOwners_eq,Index.bodies_eq,owners_eq,o,mb,db]
    · cases t : d.tparams.isEmpty <;> simpa [Need.selects,t] using h
  · cases h

private def Need.ok (l : Kernel) (qs : List Site) (p : Site) (f : FnInfo) (n : Need) :=
  Located l qs p f n.home n.decl n.body

private def reuse? {p f} (n u : Need) (h : n.ok l qs p f) :
    Option (Shown (u.ok l qs p f)) := do
  let ⟨home⟩ ← same? u.home n.home
  let ⟨params⟩ ← same? (u.decl.params.map Param.name) (n.decl.params.map Param.name)
  let ⟨body⟩ ← sure (SourceEq.syn u.body n.body = true)
  some ⟨by
    have len := congrArg List.length params
    simp only [List.length_map] at len
    unfold Need.ok Located
    rw [home,params,len,(SourceEq.syn_eq _ _).mp body]
    exact h⟩

private def resolves? (l : Kernel) (qs : List Site) (dest : List (Destination l qs)) (src : List Module)
    (p : Site) (cat : Catalogue p) (ip : p ∈ qs) (initial : Thunk (Option (Shown (Base l qs p)))) :
    Option (Shown (∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.w.fns,
      ∀ f, q.2.state = .done f → named (viewOf p.mods p.w mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body src mod.name x = some (m',g) → g.body = some b →
        Located l qs p f m' g b)) := do
  let needs := needed src p
  let get := byKey needs
  let ⟨all⟩ ← every (P := fun q : String × FnEntry => ∀ f, q.2.state = .done f →
      ∀ n ∈ get.get q.1, n.ok l qs p f) p.w.fns fun (k,e) i => do
    match st : e.state with
    | .pending | .busy => some ⟨fun _ h => by cases st.symm.trans h⟩
    | .done f =>
      let checkOne : (n : Need) → Option (Shown (n.ok l qs p f)) := fun n =>
        localEntry? l qs p cat ip initial k e i f st n.home n.decl n.body <|>
        locate? l qs dest p f n.home n.decl n.body
      match eq : get.get k with
      | [] => some ⟨fun _ _ n h => by rw [eq] at h; cases h⟩
      | n::ns =>
        let ⟨first⟩ ← checkOne n
        let ⟨more⟩ ← every (P := Need.ok l qs p f) ns fun u _ =>
          reuse? n u first <|> checkOne u
        some ⟨by
          intro g hg u hu
          cases st.symm.trans hg
          rw [eq] at hu
          rcases List.mem_cons.mp hu with rfl | mem
          · exact first
          · exact more _ mem⟩
  some ⟨by
    intro m im x ix q iq f st h home g b mb db
    obtain ⟨n,i,j,rfl,rfl,rfl⟩ := requested im ix h mb db
    exact all q iq f st n (by rw [show get.get q.1 = _ from byKey_eq needs q.1]; exact List.mem_filter.mpr ⟨by simpa only [needs,needed_eq] using i,j⟩)⟩

private def validVia (test : {f : BodyTable.Test // f = BodyTable.plain}) (l : Kernel) (qs : List Site) (src : List Module)
    (marks : {f // f = marked? (pieces qs)}) : Option (Shown (Valid l qs src)) := do
  let dest : List (Destination l qs) := qs.attach.reverse.map fun q => ⟨q,.mk fun _ => baseVia test l qs marks q.val q.property,catalogue q.val⟩
  let ⟨names⟩ ← every (P := fun p : Site => ∀ x ∈ fnNames p.mods, (x == "refl") = false ∧
    isUpper x = false) qs fun _ _ => every _ fun _ _ => sure _
  let ⟨found⟩ ← every (P := fun a : Destination l qs => let p := a.1.val; ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.w.fns,
    ∀ f, q.2.state = .done f → named (viewOf p.mods p.w mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body src mod.name x = some (m',g) → g.body = some b →
        Located l qs p f m' g b) dest fun ⟨⟨p,ip⟩,initial,cat⟩ _ =>
          resolves? l qs dest src p cat ip initial
  some ⟨names,fun p ip =>
    found ⟨⟨p,ip⟩,.mk fun _ => baseVia test l qs marks p ip,catalogue p⟩
      (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_attach qs ⟨p,ip⟩)))⟩

def valid? (test : {f : BodyTable.Test // f = BodyTable.plain}) (l : Kernel) (qs : List Site) (src : List Module) :=
  validVia test l qs src ⟨_,rfl⟩

private def checked (test : {f : BodyTable.Test // f = BodyTable.plain}) (l : Kernel) (qs : List Site) (src : List Module) :=
  validVia test l qs src (shared (pieces qs))

@[csimp] theorem valid_eq : @valid? = @checked := by
  funext test l qs src
  unfold checked valid?
  rw [show shared (pieces qs) = ⟨_,rfl⟩ from Subtype.ext (shared _).property]

#print axioms valid?
#print axioms Valid.program
end Worlds
end Surface.Reread
