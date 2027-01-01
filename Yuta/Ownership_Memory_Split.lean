import Yuta.Ownership_Memory_Boxes
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits)

variable {D : Fams} {g : Ctx} {σ : Sub} {b c : Book} {r : Rho} {u v : Uses}
  {ms : List YutaUsage.Grant} {xs : List Expr} {m n : YutaUsage.Grant} {fs : Stack}
  {S x y A B : Expr} {s : Yuta.Typing.Sig}

theorem pairAsks (tab : Tabled D) (ck : Checked D (.pack S x y)) (view : Join S (.sigma m n A B)) :
    Asks D.sig [] ⟨m,A⟩ ∧ Asks D.sig [] ⟨n,Yuta.Term.subst [x] B⟩ := by
  obtain ⟨typed,_⟩ := ck.has.pack
  cases ck.shown with
  | pack other sh _ _ give _ =>
    obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans other).sigma
    obtain ⟨_,p,q⟩ := view
    obtain ⟨C,E,rfl,l,r⟩ := q.sigma
    have showS := multiShown tab.table.2.ready tab.table.2.plain .nil sh ⟨_,typed.choose_spec⟩ p
    cases showS with
    | sigma a d _ _ =>
      refine ⟨fun z => (a z).join l.join.symm,?_⟩
      intro z
      have cp := (d z).join r.join.symm
      rw [← runPlug]
      apply cp.sub
      intro i hit
      cases i with
      | zero => exact give (eq_of_beq hit)
      | succ i => simp [marks] at hit

theorem FieldsAt.bindOne (q : FieldsAt b (m::ms) fs (x::xs)) (ok : SoundBook s b)
    (j : Yuta.Typing.Types s [] x A) (ask : Asks s [] ⟨m,A⟩) :
    ∃ o rest, fs = Option.toList o ++ rest ∧ Bound s b m x o ∧ FieldsAt b ms rest xs := by
  cases q with
  | skip off t => exact ⟨none,_,rfl,.skip off,t⟩
  | keep on pt t =>
    exact ⟨_,_,rfl,.keep on pt (fun e => pt.copy ok j (ask (by simpa using e)) (.refl _)),t⟩

theorem Bound.expand {o parts} (q : Bound s b m x o) (ex : Expand ms fs parts) :
    Expand (m::ms) (o.toList ++ fs) (o::parts) := by
  cases q with
  | skip off => exact .skip off ex
  | keep on => exact .keep on ex

theorem Bound.valid {o names ty} (q : Bound s b m x o) (eq : Agrees b names ty)
    (safe : SlotsOK (shareAt s ty) fs) : SlotsOK (shareAt s ty) (o.toList ++ fs) := by
  cases q with
  | skip => exact safe
  | keep _ p a => exact safe.cons (p.allow eq a).allows

theorem clearCons {x r} (f : Clear [x]) (g : Clear r) : Clear (x::r) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact f y (.head _)
  · exact g y m

theorem evalSplit {ty z w t motive} (tab : Tabled D)
    (sm : Smaller D (Yuta.Metatheory.run σ (.split x motive t)))
    (j : Yuta.Typing.Types D.sig g x ty) (view : Join ty (.sigma m n A B))
    (sub : Paid (Yuta.Typing.flat D.sig) g x z u)
    (body : Paid (Yuta.Typing.flat D.sig) (⟨n,B⟩::⟨m,A⟩::g) t w v)
    (left : Fits m (v 1)) (right : Fits n (v 0))
    (maps : Yuta.Typing.Maps D.sig σ g [])
    (st : Stock D.sig b g σ r (plus u (tail (tail v))) (Tree.split m n z w).reads)
    (ok : SoundBook D.sig b) (ck : Checked D (Yuta.Metatheory.run σ (.split x motive t))) :
    ResultOf D (Yuta.Metatheory.run σ (.split x motive t)) b r (.split m n z w) := by
  rw [runSplit] at sm ck ⊢
  have use : Stock D.sig b g σ r (plus u (tail (tail v))) (fun i => z.reads i || w.reads (i+2)) := st
  obtain ⟨c,val,result,e,h,red,pt,ev⟩ := sm _ (.single (.inr .splitX))
    rfl sub maps (use.first sub.tracks) ok ck.split
  have sig := tab.table.2.ready.tidy
  have pair := Yuta.Typing.multiType sig (Yuta.Typing.substitution sig (j.conv view) maps) red
  rw [runSigma] at pair
  obtain ⟨S,a,d,rfl,lands,C,_,eq1,eq2,args⟩ := (pt.head h pair).pair
  cases args; rename_i ta rest
  cases rest; rename_i td _
  have chk := ck.split.star tab red
  obtain ⟨ask1,ask2⟩ := pairAsks tab chk lands
  have ja := (show Yuta.Typing.Types D.sig [] a C from by simpa using ta).conv eq1
  have jd := td.conv (eq2.plugBoth [a])
  rw [Compute.beta] at jd
  rw [Compute.beta] at ask2
  cases val with
  | unit | moved => cases pt.1
  | ptr i =>
    obtain ⟨_,get,src,_⟩ := pt.lookup h
    cases src with
    | pair alt fields =>
      obtain ⟨rfl,rfl,_,_⟩ := (lands.symm.trans alt).sigma
      obtain ⟨o,rest,rfl,b1,ex⟩ := fields.bindOne h ja ask1
      obtain ⟨p,fin,rfl,b2,endFields⟩ := ex.bindOne h jd ask2
      cases endFields
      have step := Compute.starSplit (m := Yuta.Metatheory.run (up σ) motive)
        (t := Yuta.Metatheory.run (up (up σ)) t) red .refl .refl
      have cut : Red (.split (.pack S a d) (Yuta.Metatheory.run (up σ) motive) (Yuta.Metatheory.run (up (up σ)) t))
          (Yuta.Metatheory.run (Yuta.Metatheory.Sub.put (Yuta.Metatheory.Sub.put σ a) d) t) := by
        rw [← Compute.two]; exact .pair
      have mask : Mask (tail v) (fun i => w.reads (i+1)) := fun i => body.tracks (i+1)
      have rem := (use.second sub.tracks (fun i => body.tracks (i+2))).ext e
      have stock := b2.push (A := B) body.tracks right (b1.push (A := A) mask left rem)
      have go := step.trans (.cons cut.par .refl)
      obtain ⟨f,y,T,ext,sound,star,point,run⟩ := sm _ ((Compute.Upto.star step).over (.single (.inl cut)))
        rfl body (Yuta.Metatheory.ContextMap.snoc (Yuta.Metatheory.ContextMap.snoc maps ja) jd) stock h (ck.star tab go)
      refine ⟨f,y,T,e.trans ext,sound,go.trans star,point,?_⟩
      intro names τ eq
      have pre := ext.prev eq
      have clear := clearCons (b2.clear body.tracks right) (b1.clear mask left)
      rw [show (Tree.split m n z w).reads = (fun i => z.reads i || w.reads (i+2)) from rfl,burn_or]
      exact .split (spent := [if w.reads 0 then p.map retire else p,if w.reads 1 then o.map retire else o]) (ev _ _ pre) get (b1.valid pre (b2.valid pre (by simp [SlotsOK])))
        (b1.expand (b2.expand .nil)) (run _ _ eq) rfl clear

end Yuta.Memory
