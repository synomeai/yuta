import Yuta.Surface_Transparency_Reading_Entry

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Yuta.Admission.Moves Judgement
open _root_.Yuta.Typing (Declared)
variable {θ : SigMap} {c d : Case} {v : View} {L : String → Prop}
  {a t b : Expr} {hs : Hints} {n : Nat} {e : Syn} {want : Option Expr} {z : String}

/-- Removing the reader's fresh global and plugging a closed argument
commutes with reading, for the term and its dependent type. -/
theorem readUnder {D : Language}
    (decl : Declared D.sig) (full : D.sig.holes = [])
    (H : Here D.sig D.marks L θ v c) (scope : Resolves D θ v) (ka : In L 0 a)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    {x : Expr} (sh : Shut x) (j : El D.sig.fams x (θ.act a))
    (w : Wants D.sig (One (SigMap.set θ (freshName c.next) x)) (More L c) want) :
    let openTerm := fun r => θ.act (replace (.global (freshName c.next)) (.var 0) 0 r)
    Reads D [] ((z,x,θ.act a)::inputs θ v.vars) e
      (Yuta.Term.subst [x] (openTerm t)) (Yuta.Term.subst [x] (openTerm b)) := by
  let η := SigMap.set θ (freshName c.next) x
  have ext := extSet H.made θ x
  have at_ : η.act (.global (freshName c.next)) = x := by unfold η; rw [SigMap.act,setHere]
  have more := (H.more ka sh j).bind z (u := .global (freshName c.next)) (a := a)
    (.inr rfl) (ka.mono fun _ => .inl) (by rw [at_,ext.act ka]; exact j)
  have typed := typedTerm decl full more w q
  intro openTerm
  have eq : ∀ {r}, In (More L c) 0 r → Yuta.Term.subst [x] (openTerm r) = η.act r := by
    intro r live
    rw [← runPlug]
    exact boundAct H.good.right.names.closed sh live
  have scope' : Resolves D η {v with vars := (z,.global (freshName c.next),a)::v.vars} :=
    scope.on H ext
  have read := allTerms decl full e scope' more w q
  have input : inputs η ((z,.global (freshName c.next),a)::v.vars) =
      (z,x,θ.act a)::inputs θ v.vars := by
    change (_,η.act _,η.act _)::inputs η v.vars = _
    rw [at_,ext.act ka,inputs_ext H.made ext]
  rw [eq typed.live,eq typed.type,← input]
  exact read

/-- The open body is read once, even in a nonempty local context.
The two let expressions have the same substituted term and dependent
type. The existing comparison checks the replacement against x. -/
theorem readLet {D : Language} {f g x nx dx wx checkPos label result}
    (decl : Declared D.sig) (full : D.sig.holes = [])
    (H : Here D.sig D.marks L θ v c) (scope : Resolves D θ v)
    (lx : Wants D.sig (One θ) L wx)
    (left : term hs nx f wx v c = .ok ((x,a),dx))
    (right : everywhere 256 (sameBody hs checkPos label g a x) v c = .ok result)
    (w : Wants D.sig (One (SigMap.set θ (freshName c.next) (θ.act x))) (More L c) want)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    (p pos : Pos) (usage : Option YutaUsage.Grant) :
    let plug := fun l => Yuta.Term.subst [θ.act x] (θ.act (replace (.global (freshName c.next)) (.var 0) 0 l))
    let read := fun arg => Reads D [] (inputs θ v.vars)
      (.bind p usage (.var pos z) none arg e) (plug t) (plug b)
    read f ∧ read g := by
  have input := typedTerm decl full H lx left
  have body := readUnder decl full H scope input.type q (H.good.shut input.live) (input.mean θ rfl) w
  exact ⟨.bind .none (allTerms decl full f scope H lx left) .var body,
    .bind .none (comparedBody decl full scope H input.ty input.live right) .var body⟩

#print axioms readUnder
#print axioms readLet
end Surface.Reread.Reduce
