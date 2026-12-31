import Yuta.Surface.Transparency.Reading.Forms

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}
  {p : Pos} {ps : List Surface.Param} {body : Syn}

def Resolves (D : Language) (θ : SigMap) (v : View) :=
  ∀ x f, Names v x f → (x == "refl") = false ∧ D.names x (θ.act (.global f.key)) (θ.act f.ty)

def Broad (D : Language) (hs : Hints) (e : Syn) :=
  ∀ {v θ L}, Resolves D θ v → Extract D θ v L hs e

theorem Resolves.on {c η} (r : Resolves D θ v) (H : Here D.sig D.marks L θ v c)
    (e : Ext L θ η) : Resolves D η v := by
  intro x f n
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := id n
  obtain ⟨a,b⟩ := H.made.known.fns key en f mi st
  rw [e.act (show In L 0 (.global f.key) from H.made.plain _ a),e.act (b.mono H.made.plain)]
  exact r x f n

variable (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem extractRepresented {c g t n}
    (H : Here D.sig D.marks L θ v c) (k : IsTy D.sig (One θ) L g)
    (kt : In L 0 t) (rep : Represents (check hs n body) p v c ps g t)
    (child : ∀ {vars η K}, Ext L θ η →
      List.map Prod.fst vars = ps.reverse.map Surface.Param.name ++ v.vars.map Prod.fst →
      Extract D η {v with vars} K hs body) :
    Reads D [] (inputs θ v.vars) (Closure.resume p ⟨inputs θ v.vars,ps,body⟩)
      (θ.act t) (θ.act g) := by
  have checks : ChecksBody D.sig (check hs n body) := fun m j => (reads decl full hs n).check _ _ m j
  induction ps generalizing L θ v c g t with
  | nil =>
    obtain ⟨e,r,d,J,η,H',sub,ext,q,meets⟩ := rep.result decl full checks H k kt
    have k' : IsTy D.sig (One η) J g :=
      ⟨k.live.mono sub,fun _ eq => by cases eq; rw [ext.act k.live]; exact k.mean θ rfl⟩
    have j := extractCheck decl full (v := v) (child (vars := v.vars) ext rfl) H' k' q
    rw [ext.act k.live,inputs_ext H.made ext] at j
    exact .compare j (.ofMeets meets)
  | cons x xs inner =>
    obtain ⟨k₁,m₁,X,B,b,run,next,act⟩ := rep.step checks H kt
    have i : TypedSub D.sig L θ v c := ⟨H.made,H.good⟩
    obtain ⟨eg,step⟩ := i.domain k.live run
    have kp := settleIn' (fun k t j => (H.made.known.defs k t j).2.mono H.made.plain)
      H.made.prepared.scoped run k.live
    change Reads D [] _ (.lam p (x::xs) body) _ _
    refine .conv (.fn ?_) (.compute eg.symm)
    intro u sh j
    obtain ⟨i',kb,tB⟩ := step x.name u sh j
    obtain ⟨live,beta⟩ := act u sh i'.made kb
    have ext := extSet H.made θ u
    let η := SigMap.set θ (freshName c.next) u
    have at_ : η.act (.global (freshName c.next)) = u := by unfold η; rw [SigMap.act,setHere]
    have H' := (H.more kp.1 sh j).bind x.name (u := .global (freshName c.next)) (a := X)
      (.inr rfl) (kp.1.mono fun _ => .inl) (by rw [at_,ext.act kp.1]; exact j)
    have ih := inner H' ⟨kb,fun _ eq => by cases eq; rw [tB]; exact ((k.mean θ rfl).conv eg).ofPi.2 _ j⟩
      live next (by
        intro vars η K more names
        apply child (ext.trans more fun _ => .inl)
        simpa using names)
    have input : inputs η ((x.name,.global (freshName c.next),X)::v.vars) =
        (x.name,u,θ.act X)::inputs θ v.vars := by
      change (_,η.act _,η.act _)::inputs η v.vars = _
      rw [at_,ext.act kp.1,inputs_ext H.made ext]
    change Reads D [] (inputs η ((x.name,.global (freshName c.next),X)::v.vars))
      (Closure.resume p ⟨inputs η ((x.name,.global (freshName c.next),X)::v.vars),xs,body⟩)
      (η.act _) (η.act _) at ih
    rw [input,tB] at ih
    exact .compare ih (.equal (.compute beta))

theorem extractLambda (child : ∀ {vars η K}, Ext L θ η →
      List.map Prod.fst vars = ps.reverse.map Surface.Param.name ++ v.vars.map Prod.fst →
      Extract D η {v with vars} K hs body) :
    Extract D θ v L hs (.lam p ps body) := by
  intro n c d want t a H w q
  obtain _|n := n
  · cases q
  unfold term at q
  cases want with
  | none => cases q
  | some g =>
    dsimp only at q
    obtain ⟨_,rfl,_⟩ := Hints.lambda_sound hs q
    obtain ⟨kt,rep⟩ := represents (s := D.sig) (fun m j => (reads decl full hs n).check _ _ m j)
      H (w _ rfl).live q
    have r := extractRepresented decl full H (w _ rfl) kt rep child
    cases ps with
    | nil => exact .unitFn r
    | cons => exact r


#print axioms extractLambda
end Surface.Reread.Reduce
