import Yuta.Surface.ComparedEntry

/-! The linked world and each part have a common interface. The record
keeps the selection used by compareWith. No hint comes from this record. -/
namespace Surface.Reread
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
def Site.map (q : Site) := after (q.fill.map id) (q.own.map ("?" ++ ·))
def Site.ran (q : Site) := ∃ hs, compareWith hs q.mods q.w none q.rules = .ok ()

namespace Worlds
def pieces (qs : List Site) := qs.map (·.placement.piece)
def Base (l : Kernel) (qs : List Site) (q : Site) :=
  Here l.fams.sig (marksOf (pieces qs)) Plain q.map
    (actualView q.mods q.w default [] false "") (startOf q.w)

def views (l : Kernel) (qs : List Site) : Views₀ := fun θ c m v =>
  ∃ q ∈ qs, Base l qs q ∧ actualViews q.mods q.w q.map θ c m v

def base? (l : Kernel) (qs : List Site) (q : Site) (mem : q ∈ qs) :
    Option (Shown (Base l qs q)) := do
  let ms := q.mods
  let w := q.w
  let p := q.placement
  let v := viewOf ms p.world default [] false
  let θ := p.piece.map
  let ⟨whole⟩ ← sure (l.module.items.all (·.body.isSome) = true)
  have z : l.module.scope.ctx = [] := by rw [l.module.eq]; exact OneContext.wholeCtx (List.all_eq_true.mp whole)
  let ⟨G⟩ ← ground? p.own p.holes v w.env.kernel fun _ => rfl
  let ⟨_,F⟩ ← fit? p v w.env.kernel l z
  let ⟨M⟩ ← marked? (pieces qs) p.piece (List.mem_map_of_mem mem) v rfl
  let bs := bodiesOf (comparedWorld w)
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
  some ⟨by
    have fact : ∀ k i t, (actualView ms w default [] false "").bodies k = some (i,t) →
        Plain k ∧ In Plain 0 t ∧ Agree θ (.global k) t := by
      intro k i t q
      obtain ⟨r,found,ok⟩ := Option.bind_eq_some_iff.mp q
      exact names _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found) _ _ ok
    have log := l.log.tabled.table
    have H := Ground.here G F log.1 log.2.closed M rfl
    obtain ⟨⟨⟨_,a,b,c,d,e,f,g,h⟩,i,j,k,u,o,r,y⟩,⟨⟨old,A,B,C,D⟩,E,J,K⟩,mk⟩ := H
    exact ⟨⟨⟨fun key n t q => ⟨(fact _ _ _ q).1,(fact _ _ _ q).2.1⟩,a,b,c,d,e,f,g,h⟩,i,j,k,u,o,r,y⟩,
      ⟨⟨⟨old.closed,fun key n t q => (fact _ _ _ q).2.2⟩,A,fun key n f q => by
        obtain ⟨g,s⟩ := B key n f q
        exact ⟨g,s.found,s.front,s.size,s.rows,s.indices⟩,C,D⟩,E,J,K⟩,
      ⟨mk.names,mk.same,mk.once,mk.eq,mk.data,mk.known⟩⟩⟩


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

/-- Check the initial context once, and only for sites that supply a body. -/
private abbrev Destination (l : Kernel) (qs : List Site) :=
  (q : {q // q ∈ qs}) × Thunk (Option (Shown (Base l qs q.val)))

private def first? {α : Type} {P : Prop} : (xs : List α) →
    (∀ a ∈ xs, Option (Shown P)) → Option (Shown P)
  | [],_ => none
  | x::xs,test => match test x (.head _) with
    | some h => some h
    | none => first? xs fun a i => test a (.tail _ i)

private def locate? (l : Kernel) (qs : List Site) (dest : List (Destination l qs)) (p : Site) (f : FnInfo)
    (home : String) (g : FnDecl) (b : Syn) : Option (Shown (Located l qs p f home g b)) := do
  match zb : b with
  | .name pos x ts =>
    if z : (x = "refl" ∧ ts.isEmpty = true) ∧ "refl" ∉ g.params.map Param.name ∧
        proofB (eqsOf (pieces qs)) g.params.length (p.map.act f.ty) = true then
      return ⟨.inl ⟨pos,by simp [zb,z.1.1,List.isEmpty_iff.mp z.1.2],z.2.1,endsOf eqsMark z.2.2⟩⟩
  | _ => pure ()
  first? dest fun ⟨⟨q,iq⟩,initial⟩ _ => first? q.mods fun m im => do
    let ⟨homeEq⟩ ← same? m.name home
    let ⟨allow⟩ ← sure (q.rules.of.any (!·.contains m.name) = false)
    first? m.items fun it i => do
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
          first? q.w.fns fun (k,e) entry => do
            let ⟨key⟩ ← sure ((k == base || k.startsWith (base ++ "[")) = true)
            let ⟨skip⟩ ← sure (q.rules.done.contains k = false)
            match st : e.state with
            | .busy | .pending => none
            | .done f' =>
              let ⟨same⟩ ← same? f'.key k
              match df : q.defs.lookup f'.key with
              | none => none
              | some whole =>
                let ⟨et⟩ ← even? (p.map.act f.ty) (q.map.act f'.ty)
                let ⟨eg⟩ ← even? (p.map.glob f.key) (q.map.glob f'.key)
                let ⟨baseOK⟩ ← initial.get
                some ⟨.inr ⟨q,iq,baseOK,m,im,homeEq,allow,d,ie ▸ i,db.trans (congrArg some ((SourceEq.syn_eq _ _).mp eq)),
                  params,k,e,f',whole,entry,st,same,key,skip,by rw [← q.correct]; exact df,eg,et⟩⟩

/-- In the common case the entry belongs to this very site. The two
terms and types are identical, so their expanded syntax need not be
allocated and compared at every reference to the same declaration. -/
private def localEntry? (l : Kernel) (qs : List Site) (p : Site) (ip : p ∈ qs)
    (initial : Thunk (Option (Shown (Base l qs p)))) (k : String) (e : FnEntry)
    (entry : (k,e) ∈ p.w.fns) (f : FnInfo) (st : e.state = .done f)
    (home : String) (g : FnDecl) (b : Syn) : Option (Shown (Located l qs p f home g b)) := do
  let ⟨same⟩ ← same? f.key k
  let ⟨skip⟩ ← sure (p.rules.done.contains k = false)
  match df : p.defs.lookup f.key with
  | none => none
  | some whole =>
    first? p.mods fun m im => do
      let ⟨homeEq⟩ ← same? m.name home
      let ⟨allow⟩ ← sure (p.rules.of.any (!·.contains m.name) = false)
      first? m.items fun it i => do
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
              params,k,e,f,whole,entry,st,same,key,skip,by rw [← p.correct]; exact df,.refl _,.refl _⟩⟩

private def resolves? (l : Kernel) (qs : List Site) (dest : List (Destination l qs)) (src : List Module) (p : Site)
    (ip : p ∈ qs) (initial : Thunk (Option (Shown (Base l qs p))))
    (mod : Module) (x : String) : Option (Shown (∀ q ∈ p.w.fns, ∀ f, q.2.state = .done f →
      named (viewOf p.mods p.w mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body src mod.name x = some (m',g) → g.body = some b →
        Located l qs p f m' g b)) := do
  let v := viewOf p.mods p.w mod [] false
  match o : ownerOf v x with
  | none => some ⟨fun _ _ _ _ n => by change named v _ _ = _ at n; unfold named at n; rw [o] at n; cases n⟩
  | some (owner,d) =>
    match mb : Meaning.body src mod.name x with
    | none => some ⟨fun _ _ _ _ _ _ _ _ h => by cases mb.symm.trans h⟩
    | some (m',g) =>
      match r : g.body with
      | none => some ⟨fun _ _ _ _ _ _ _ _ h k => by cases mb.symm.trans h; cases r.symm.trans k⟩
      | some b =>
        let base := baseOf v owner d
        let test := fun k : String => if d.tparams.isEmpty then k == base else k.startsWith (base ++ "[")
        have testEq (k) : named v x k = test k := by unfold named; rw [o]
        every _ fun (key,e) entry => do
          if n : test key = true then
            match st : e.state with
            | .pending | .busy => some ⟨fun _ h => by cases st.symm.trans h⟩
            | .done f =>
              let ⟨t⟩ ← localEntry? l qs p ip initial key e entry f st m' g b <|>
                locate? l qs dest p f m' g b
              some ⟨fun _ h _ _ _ _ k j => by
                cases st.symm.trans h; cases mb.symm.trans k; cases r.symm.trans j; exact t⟩
          else some ⟨fun _ _ h => (n ((testEq key).symm.trans h)).elim⟩

def valid? (l : Kernel) (qs : List Site) (src : List Module) : Option (Shown (Valid l qs src)) := do
  let dest : List (Destination l qs) := qs.attach.reverse.map fun q => ⟨q,.mk fun _ => base? l qs q.val q.property⟩
  let ⟨names⟩ ← every (P := fun p : Site => ∀ x ∈ fnNames p.mods, (x == "refl") = false ∧
    isUpper x = false) qs fun _ _ => every _ fun _ _ => sure _
  let ⟨found⟩ ← every (P := fun a : Destination l qs => let p := a.1.val; ∀ mod ∈ p.mods, ∀ x ∈ fnNames p.mods, ∀ q ∈ p.w.fns,
    ∀ f, q.2.state = .done f → named (viewOf p.mods p.w mod [] false) x q.1 = true →
      ∀ m' g b, Meaning.body src mod.name x = some (m',g) → g.body = some b →
        Located l qs p f m' g b) dest fun ⟨⟨p,ip⟩,initial⟩ _ => every _ fun m _ => every _ fun x _ =>
          resolves? l qs dest src p ip initial m x
  some ⟨names,fun p ip =>
    found ⟨⟨p,ip⟩,.mk fun _ => base? l qs p ip⟩
      (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_attach qs ⟨p,ip⟩)))⟩

#print axioms valid?
#print axioms Valid.program
end Worlds
end Surface.Reread
