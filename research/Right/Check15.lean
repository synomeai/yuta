import Tests.SourceProof.SingleWorld
import Tests.LambdaHints
import Tests.EmptyArms

namespace Right.Check15
open Surface Surface.Reread Yuta.Term Yuta.Metatheory

/-- Test-only construction of the static facts. No reading of a declaration,
and no call to certifyWith. -/
def context? (ms : List Surface.Spec) (w : World) :
    Option (Shown (Here w.env.kernel.fams.sig (marksOf [wholePiece ms w]) Plain
      (wholePiece ms w).map (actualView ms w default [] false "") (startOf w))) := do
  let l := w.env.kernel
  let p := placing ms w l {}
  let v := viewOf ms p.world default [] false
  let θ := p.piece.map
  let ⟨whole⟩ ← sure (l.module.items.all (·.body.isSome) = true)
  have z : l.module.scope.ctx = [] := by rw [l.module.eq]; exact Yuta.Admission.wholeCtx (List.all_eq_true.mp whole)
  let ⟨G⟩ ← ground? p.own p.holes v l fun _ => rfl
  let ⟨_,F⟩ ← fit? p v l l z
  let ⟨M⟩ ← marked? [p.piece] p.piece (.head _) v rfl
  let bs := bodiesOf (comparedWorld w)
  let ⟨names⟩ ← every (P := fun pair : String × Thunk (Option (Nat × Expr)) =>
      ∀ i t, pair.2.get = some (i,t) → Plain pair.1 ∧ In Plain 0 t ∧ Agree θ (.global pair.1) t)
    bs.toList fun (key,value) _ => do
      match e : value.get with
      | none => some ⟨fun _ _ q => by dsimp only at q; rw [e] at q; cases q⟩
      | some (_,t) =>
        let ⟨a⟩ ← sure (plainB key = true)
        let ⟨b⟩ ← sure (inB 0 t = true)
        let ⟨j⟩ ← even? (θ.glob key) (θ.act t)
        some ⟨fun _ _ q => by dsimp only at q; rw [e] at q; cases q; exact ⟨plainOf a,inOf _ b,by unfold Agree; rw [Reread.SigMap.act]; exact j⟩⟩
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

private def resolves? (ms : List Surface.Spec) (w : World) (m : Surface.Spec) (x : String) :
    Option (Shown (∀ owner d home g,
      let v := actualView ms w m [] false ""
      ownerOf v x = some (owner,d) →
      Meaning.body (Placing.sources ms (wholeOf ms w)) m.name x = some (home,g) →
      baseOf v owner d = home ++ "." ++ g.name)) := do
  let v := actualView ms w m [] false ""
  match a : ownerOf v x with
  | none => some ⟨fun _ _ _ _ h _ => by cases a.symm.trans h⟩
  | some (o,d) =>
    match b : Meaning.body (Placing.sources ms (wholeOf ms w)) m.name x with
    | none => some ⟨fun _ _ _ _ _ h => by cases b.symm.trans h⟩
    | some (home,g) =>
      let ⟨eq⟩ ← same? (baseOf v o d) (home ++ "." ++ g.name)
      some ⟨fun _ _ _ _ h j => by cases a.symm.trans h; cases b.symm.trans j; exact eq⟩

private def available? (w : World) (m : Surface.Spec) (d : FnDecl) :
    Option (Shown (d.law = false → d.body.isSome = true →
      ∀ k e f, (k,e) ∈ w.fns → e.state = .done f →
      (k == m.name ++ "." ++ d.name || k.startsWith (m.name ++ "." ++ d.name ++ "[")) = true →
      ∃ t, (running w).lookup k = some t)) := do
  let base := m.name ++ "." ++ d.name
  let ⟨h⟩ ← every (P := fun r : String × FnEntry => d.law = false → d.body.isSome = true →
    ∀ f, r.2.state = .done f → (r.1 == base || r.1.startsWith (base ++ "[")) = true →
    ((running w).lookup r.1).isSome = true) w.fns fun r _ => do
      match a : r.2.state with
      | .done f =>
        let ⟨k⟩ ← sure (d.law = false → d.body.isSome = true →
          (r.1 == base || r.1.startsWith (base ++ "[")) = true → ((running w).lookup r.1).isSome = true)
        some ⟨fun x y _ _ => k x y⟩
      | .pending | .busy => some ⟨fun _ _ _ eq => by cases a.symm.trans eq⟩
  some ⟨fun a b k e f mem st q => Option.isSome_iff_exists.mp (h (k,e) mem a b f st q)⟩

def single? (ms : List Surface.Spec) (w : World) : Option (Shown (SingleWorld ms w)) := do
  let ⟨context⟩ ← context? ms w
  let ⟨names⟩ ← every (P := fun x => (x == "refl") = false ∧ isUpper x = false) (fnNames ms) fun _ _ => sure _
  let ⟨keys⟩ ← every (P := fun r : String × FnEntry => ∀ f, r.2.state = .done f → f.key = r.1)
    w.fns fun r _ => do
      match a : r.2.state with
      | .done f =>
        let ⟨k⟩ ← same? f.key r.1
        some ⟨fun _ eq => by cases a.symm.trans eq; exact k⟩
      | .pending | .busy => some ⟨fun _ eq => by cases a.symm.trans eq⟩
  let ⟨defs⟩ ← every (P := fun m : Surface.Spec => ∀ i ∈ m.items, ∀ d : FnDecl, i = .fn d →
      "refl" ∉ d.params.map Param.name ∧ (d.law = false → d.body.isSome = true →
      ∀ k e f, (k,e) ∈ w.fns → e.state = .done f →
      (k == m.name ++ "." ++ d.name || k.startsWith (m.name ++ "." ++ d.name ++ "[")) = true →
      ∃ t, (running w).lookup k = some t)) ms fun m _ => every _ fun i _ => do
        match item : i with
        | .fn d =>
          let ⟨p⟩ ← sure ("refl" ∉ d.params.map Param.name)
          let ⟨q⟩ ← available? w m d
          some ⟨fun _ e => by cases item.symm.trans e; exact ⟨p,q⟩⟩
        | .data .. | .use .. => some ⟨fun _ e => by cases item.symm.trans e⟩
  let ⟨lookup⟩ ← every (P := fun m : Surface.Spec => ∀ x ∈ fnNames ms, ∀ owner d home g,
    let v := actualView ms w m [] false ""
    ownerOf v x = some (owner,d) →
    Meaning.body (Placing.sources ms (wholeOf ms w)) m.name x = some (home,g) →
    baseOf v owner d = home ++ "." ++ g.name) ms fun m _ => every _ fun x _ => resolves? ms w m x
  some ⟨⟨context,names,fun m i d j => (defs m i _ j d rfl).1,
    fun k e f i => keys (k,e) i f,fun m i d j => (defs m i _ j d rfl).2,
    fun m i x owner d home g a => by
      obtain ⟨_,mem,j,e⟩ := ownerMem a
      exact lookup m i x (fnNamed mem j e) owner d home g a⟩⟩

/-- Exercise the direct theorem with exactly the table used by the run. -/
def answer? (H : Tables) (all : List Surface.Spec) (b : World) (m x : String) :
    Option {val : Meaning.Val // ∃ ms r, b.core.written all = .ok ms ∧
      meant? [wholePiece ms b.core] m x = some r ∧
      ∀ K, At b.core.env.kernel.fams.sig (marksOf [wholePiece ms b.core])
        (Placing.sources ms (wholeOf ms b.core)) K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)} := do
  match parts : b.substitutions with
  | _::_ => none
  | [] =>
    match written : b.core.written all with
    | .error _ => none
    | .ok ms =>
      let ⟨facts⟩ ← single? ms b.core
      match q : everythingWith H all b with
      | .error _ => none
      | .ok _ =>
        match find : meant? [wholePiece ms b.core] m x with
        | none => none
        | some r =>
          match run : Meaning.evalAt (Placing.sources ms (wholeOf ms b.core)) 100 m [] (.name {} x []) with
          | none => none
          | some val => some ⟨val,ms,r,written,find,SingleWorld.answer H parts written q facts find run⟩

#print axioms answer?
#print axioms single?
def inspect (ms : List Surface.Spec) : IO Unit := do
  let b ← IO.ofExcept (Surface.build ms)
  IO.ofExcept (everything ms b)
  let full ← IO.ofExcept (b.core.written ms)
  let w := b.core
  unless (single? full w).isSome do throw (.userError "single world")
  let p := wholePiece full w
  let bodies := bodiesOf p.world
  for (key,thunk) in bodies.toList do
    if let some (_,t) := thunk.get then
      unless p.map.glob key == p.map.act t do
        IO.println s!"uses computation: {key}"
  IO.println s!"{bodies.size} entries, {b.substitutions.length} parts"

def mainCheck : IO Unit := do
  let ms ← IO.ofExcept (parse "direct" Tests.LambdaHints.wildcard)
  let b ← IO.ofExcept (Surface.build ms)
  let h := Tables.ofWorld b
  for f in ["p","q"] do
    unless (answer? {h with linked := h.linked.reverse} ms b "M" f).isSome do
      throw (.userError s!"no answer for {f}")
  if (answer? {} ms b "M" "p").isSome then throw (.userError "unexpected answer without hints")
  for src in [Tests.LambdaHints.wildcard,Tests.EmptyArms.source "Z" "",
      "Spec M { data N { Z; S; } fn flip: N -> N { fn(x) { match x { Z => S; S => Z; } } } fn t: N { flip(Z) } }"] do
    inspect (← IO.ofExcept (parse "test" src))
  for name in ["Words","Laws","Local","Nest","Generic","Deep"] do
    IO.println name
    inspect (← IO.ofExcept (parse name (← IO.FS.readFile s!"Examples/{name}.yuta")))

end Right.Check15

def main := Right.Check15.mainCheck
