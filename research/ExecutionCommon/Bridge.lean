import Audit

/-! Two successive computations. The second may still read an alias after
the first returns. The three guards agree extensionally on every route.
Run sh check-bridge.sh <built-reference-kernel> from this directory. -/
namespace Bridge
open UK2 UK3 Yuta.Memory
open ReadSub (need keeps fixed both)
open ResultSub (supp)
open InlineRelease
open ContextRelease (touches)

theorem split3 {d g t z u} (p : Paid d g t z u) :
    ∃ k l r, u = plus (plus k l) r ∧ supp k = (need z).ask true ∧
    supp (plus k l) = (need z).use := by
  have M : Yuta.Memory.Mask u (need z).use := by rw [ReadSub.usage]; exact p.tracks
  obtain ⟨all,r,e,h⟩ := UseSplit.ofMask M
  have sub : Audit.Subset ((need z).ask true) (supp all) := by
    rw [h]; exact ResultSub.reads z true
  obtain ⟨k,l,f,hk⟩ := UseSplit.ofSubset sub
  subst all
  exact ⟨k,l,r,e,hk,h⟩

theorem pathEq (p q : Tree) (path : ReadSub.Route) :
    let j := ReadSub.join (need p) (need q)
    keeps (fixed j.use (both ((need p).ask true) (need q).use)) path =
      (keeps j path || touches (need q).use path) := by
  intro j
  induction path with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    unfold keeps ReadSub.query touches at *
    have sub := ResultSub.reads q true i
    simp only [List.any_cons]
    rw [ih]
    cases b <;> simp only [j,ReadSub.join,fixed,both] <;> grind

theorem shuffle (a b c d : Uses) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  rw [plusAssoc,plusLeft b,← plusAssoc]

abbrev observe := Audit.obs

theorem bridge {d g t e p q u v} (x : Paid d g t p u) (y : Paid d g e q v) :
    let j := ReadSub.join (need p) (need q)
    ∃ k next now ghost : Uses,
    let mid := plus k next
    let all := plus mid now
    plus u v = plus all ghost ∧
    supp k = j.ask true ∧ supp mid = both ((need p).ask true) (need q).use ∧
    supp all = j.use ∧
    close j = (fun path => !(observe all k path)) ∧
    beforeNext (close j) (need q) = (fun path => !(observe all mid path)) ∧
    inNext (close j) (need q) = (fun path => observe all mid path && !(observe all k path)) := by
  intro j
  obtain ⟨a,c,s,ex,ha,hac⟩ := split3 x
  obtain ⟨b,l,r,ey,hb,hbl⟩ := split3 y
  let k := plus a b
  let mid := plus k l
  let all := plus mid c
  have order : all = plus (plus a c) (plus b l) := by
    unfold all mid k
    rw [shuffle a c b l,plusComm c l,plusAssoc (plus a b)]
  have kEq : supp k = j.ask true := by rw [ResultSub.add,ha,hb]; rfl
  have midEq : supp mid = both ((need p).ask true) (need q).use := by
    unfold mid k
    rw [plusAssoc,ResultSub.add,ha,hbl]
  have allEq : supp all = j.use := by rw [order,ResultSub.add,hac,hbl]; rfl
  refine ⟨k,l,c,plus s r,?_,kEq,midEq,allEq,?_,?_,?_⟩
  · rw [ex,ey,shuffle (plus a c) s,← order]
  · change close j = fun path => !(observe all k path)
    unfold observe Audit.obs
    rw [allEq,kEq]
    rfl
  · change beforeNext (close j) (need q) = fun path => !(observe all mid path)
    funext path
    unfold observe Audit.obs beforeNext close
    rw [allEq,midEq,pathEq p q path]
    change _ = !(keeps j path || touches (need q).use path)
    cases keeps j path <;> cases touches (need q).use path <;> rfl
  · change inNext (close j) (need q) = fun path => observe all mid path && !(observe all k path)
    funext path
    unfold observe Audit.obs inNext close
    rw [allEq,midEq,kEq,pathEq p q path]
    change _ = ((keeps j path || touches (need q).use path) && !keeps j path)
    cases keeps j path <;> cases touches (need q).use path <;> rfl

#print axioms bridge
end Bridge
