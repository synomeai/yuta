import Yuta.Kernel.Renaming
import research.ParameterizedUnfolding
import research.AdmissionPreservation

/-! Linking renames the constants and the families of a part. What the checker
accepted before stays accepted: the types move by `Links`, the account moves by
`carry`, and `price` turns both back into the checker's own answer. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Mode Fits)
open Yuta.Decision.Total (Rule yields found require fromSome viaPi_inv viaPair_inv actual StableForm stableOfSettled reaches nf chargeLeast captureOf)

/-! ## The checker's own answer -/

section
variable {d e : Column} {θ η : SigMap} {abs : String → Bool}

theorem Renames.price (R : Renames d e θ η abs) (v : e.Ready) (distinct : Distinct e) {t} (x : Evident d t) :
    ∀ {h a}, Formed e.sig h → Types e.sig h (e.view.act (θ.act t)) a → Priced e h (θ.act t) := by
  induction x with
  | var =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨_,o,eq⟩ := j.origin
    cases o
    rename_i s
    refine ⟨?_,fun p => ?_⟩
    · rw [Allow]; exact ⟨_,by rw [s]; rfl,rfl⟩
    · cases p; exact ⟨_,by rw [Allow]; exact ⟨by rw [s]; rfl,rfl⟩,Usage.self _⟩
  | @global key =>
    intro h a w j
    obtain ⟨k,eq⟩ := R.names key
    rw [SigMap.act,eq] at j ⊢
    have named : ∀ {s i}, (s,i) ∈ e.slots.zipIdx → s.name = k → ∀ live, Allow e h live (.global k) (delta (h.length+i)) := by
      intro s i mem name live
      subst name
      rw [Allow]; exact ⟨_,position (fun a : Slot => a.name) distinct 0 mem,rfl⟩
    constructor
    · obtain ⟨_,_,mem,name⟩ := slotOf v j
      exact ⟨_,named mem name false⟩
    · intro u s
      cases s with
      | global mem name => exact ⟨_,named mem name true,Usage.self _⟩
  | univ =>
    intro h a w j
    rw [SigMap.act]
    refine ⟨⟨_,by rw [Allow]; rfl⟩,fun p => ?_⟩
    cases p; exact ⟨_,by rw [Allow]; rfl,Usage.self _⟩
  | pi m _ _ i k =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨⟨_,l⟩,_,r⟩ := Has.pi ⟨_,j⟩
    have f := R.share v w ⟨_,l⟩ m
    obtain ⟨_,p⟩ := (i w l).1
    obtain ⟨_,q⟩ := (k (.cons w l) r).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow]
    exact ⟨f,_,p,_,q,rfl⟩
  | sigma m n _ _ i k =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨⟨_,l⟩,_,r⟩ := Has.sigma ⟨_,j⟩
    have f := R.share v w ⟨_,l⟩ m
    have g := R.share v (.cons w l) ⟨_,r⟩ n
    obtain ⟨_,p⟩ := (i w l).1
    obtain ⟨_,q⟩ := (k (.cons w l) r).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow]
    exact ⟨f,g,_,p,_,q,rfl⟩
  | lam m _ _ i k =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨⟨_,l⟩,_,r⟩ := Has.lam ⟨_,j⟩
    have f := R.share v w ⟨_,l⟩ m
    obtain ⟨_,p⟩ := (i w l).1
    have body := k (.cons w l) r
    constructor
    · obtain ⟨_,q⟩ := body.1
      exact ⟨_,by rw [Allow]; exact ⟨f,_,p,_,q,fun z => by contradiction,rfl⟩⟩
    · intro u s
      cases s with
      | lam use close cap =>
        obtain ⟨_,q,b⟩ := body.2 use
        exact ⟨_,by
          rw [Allow]
          exact ⟨f,_,p,_,q,fun _ => ⟨Usage.fits b 0 close,fun many i =>
            Usage.cap (Usage.down b) (cap many) _ _ (List.getElem?_eq_getElem i.isLt)⟩,rfl⟩,Usage.down b⟩
  | app _ _ i k =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨_,b,_,_,f,y⟩ := Has.app ⟨_,j⟩
    obtain ⟨T,f',ty⟩ := hasType v.sig v w ⟨_,f⟩
    obtain ⟨_,hd,z⟩ := typeHead v.sig w f' ty
    have mid := (typeUnique f f').trans z
    obtain ⟨_,_,rfl⟩ := stablePi mid hd.2.2
    have l := i w f
    have r := k w y
    constructor
    · obtain ⟨_,p⟩ := l.1
      obtain ⟨_,q⟩ := r.1
      exact ⟨_,by rw [Allow]; exact ⟨_,hd,_,p,_,q,rfl⟩⟩
    · intro u s
      cases s with
      | app fn view fs xs =>
        obtain ⟨_,eq,_,_⟩ := ((typeUnique f fn).trans view).pi
        cases eq
        cases xs with
        | cons pay rest =>
          cases rest
          obtain ⟨_,p,c⟩ := l.2 fs
          obtain ⟨_,q,z⟩ := r.arg b pay
          exact ⟨_,by rw [Allow]; exact ⟨_,hd,_,p,_,q,rfl⟩,Usage.add c (Usage.add z (Usage.self _))⟩
  | pack _ _ _ i k l =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨⟨_,s⟩,b,c,_,_,eq,jx,jy⟩ := Has.pack ⟨_,j⟩
    obtain ⟨_,hd,_⟩ := termNormal v.sig w ⟨_,s⟩
    obtain ⟨_,_,rfl⟩ := stableSigma (eq.symm.trans hd.2.2.1.join) hd.2.2.2
    obtain ⟨_,o⟩ := (i w s).1
    have x := k w jx
    have y := l w jy
    constructor
    · obtain ⟨_,p⟩ := x.1
      obtain ⟨_,q⟩ := y.1
      exact ⟨_,by rw [Allow]; exact ⟨_,hd,_,o,_,p,_,q,rfl⟩⟩
    · intro u use
      cases use with
      | pack view pays =>
        obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans eq).sigma
        cases pays with
        | cons px more =>
          cases more with
          | cons py rest =>
            cases rest
            obtain ⟨_,p,m⟩ := x.arg _ px
            obtain ⟨_,q,n⟩ := y.arg _ py
            exact ⟨_,by rw [Allow]; exact ⟨_,hd,_,o,_,p,_,q,rfl⟩,Usage.add m (Usage.add n (Usage.self _))⟩
  | split _ _ _ i k l =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨b,c,A,B,jx⟩ := splitPair ⟨_,j⟩
    obtain ⟨X,jx',ty⟩ := hasType v.sig v w ⟨_,jx⟩
    have norm := reaches (typeSN v.sig w ty)
    have hd : Head e.sig h _ _ := ⟨w,jx'.conv norm.1.join,stableOfSettled norm.2⟩
    have mid := (typeUnique jx jx').trans norm.1.join
    obtain ⟨A',B',nf⟩ := stableSigma mid (stableOfSettled norm.2)
    rw [nf] at hd
    have ty' := stepType v.sig ty (nf ▸ norm.1)
    have p := Has.split v.sig.tidy hd.2.1 ⟨_,j⟩
    have x := i w jx
    obtain ⟨_,m⟩ := (k (.cons w ty'.choose_spec) p.1.choose_spec).1
    have t := l (pairScope w ty') p.2
    constructor
    · obtain ⟨_,p⟩ := x.1
      obtain ⟨_,q⟩ := t.1
      exact ⟨_,by rw [Allow]; exact ⟨_,hd,_,p,_,m,_,q,fun z => by contradiction,rfl⟩⟩
    · intro u use
      cases use with
      | split other view val body c1 c0 =>
        obtain ⟨rfl,rfl,fa,fb⟩ := (view.symm.trans (typeUnique other hd.2.1)).sigma
        obtain ⟨_,p,r⟩ := x.2 val
        have body := changeUse (g' := ⟨_,B'⟩::⟨_,A'⟩::h) v.sig.tidy v.closed body rfl fun i b e => by
          match i with
          | 0 => cases e; exact ⟨_,rfl,rfl,fb.symm.map (lift 1) (fun h => h.shifted 1)⟩
          | 1 => cases e; exact ⟨_,rfl,rfl,fa.symm.map (lift 2) (fun h => h.shifted 2)⟩
          | i+2 => exact ⟨b,e,rfl,.refl _⟩
        obtain ⟨_,q,s⟩ := t.2 body
        exact ⟨_,by
          rw [Allow]
          exact ⟨_,hd,_,p,_,m,_,q,fun _ => ⟨Usage.fits s 1 c1,Usage.fits s 0 c0⟩,rfl⟩,
          Usage.add r (Usage.down (Usage.down s))⟩
  | @fam xs key _ i =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨_,o,eq⟩ := j.origin
    cases o
    rename_i f found args
    have each : ∀ y ∈ xs.map θ.act, Priced e h y := by
      intro y mem
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,j⟩ := instHas args (e.view.act (θ.act x)) (List.mem_map_of_mem (List.mem_map_of_mem m))
      exact i x m w j
    obtain ⟨_,p⟩ := (Priced.args (ms := f.shape.indices.map fun _ => Mode.index) (by simpa using instLength args) each).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow]
    exact ⟨_,found,_,p,rfl⟩
  | @intro xs key n _ i =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨f,row,found,tag,args,_⟩ := j.form
    have each : ∀ y ∈ xs.map θ.act, Priced e h y := by
      intro y mem
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,j⟩ := instHas args (e.view.act (θ.act x)) (List.mem_map_of_mem (List.mem_map_of_mem m))
      exact i x m w j
    have all := Priced.args (ms := (row.fields.map (Field.binding (θ.fam key))).map Binder.mode) (by simpa using instLength args) each
    constructor
    · obtain ⟨_,p⟩ := all.1
      exact ⟨_,by rw [Allow]; exact ⟨_,found,_,tag,p⟩⟩
    · intro u s
      cases s with
      | intro other at_ pays =>
        cases found.symm.trans other
        cases tag.symm.trans at_
        obtain ⟨_,p,k⟩ := all.2 pays
        exact ⟨_,by rw [Allow]; exact ⟨_,found,_,tag,p⟩,k⟩
  | @elim m bs x key p _ _ _ i k l =>
    intro h a w j
    simp only [SigMap.act] at j ⊢
    obtain ⟨f,_,ix,⟨found,lp,lb,_,_,⟨_,jm⟩,ms⟩,jx,view⟩ := j.elimination
    have jx := jx.conv view
    obtain ⟨X,jx',ty⟩ := hasType v.sig v w ⟨_,jx⟩
    obtain ⟨_,hd,z⟩ := typeHead v.sig w jx' ty
    obtain ⟨iy,rfl,_⟩ := stableFam ((typeUnique jx jx').trans z) hd.2.2
    obtain ⟨_,o⟩ := (i w jm).1
    have xs := l w jx
    have each : ∀ y ∈ bs.map θ.act, Priced e h y := by
      intro y mem
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem m
      have lt' : n < f.shape.rows.length := by simpa using lb ▸ (by simpa using lt : n < ((bs.map θ.act).map e.view.act).length)
      obtain ⟨_,j⟩ := armsHave ms _ (List.mem_of_getElem? (zipAt (i := n) (List.getElem?_eq_getElem (by simpa using lt'))
        (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by simpa using lt)))))
      exact k _ m w (by simpa using j)
    have all := Priced.arms (ps' := iy.take f.params) (m' := e.view.act (θ.act m)) (bs := bs.map θ.act) ms (by simpa using lp)
      (by simpa using lb) (by simpa using lb) each
    constructor
    · obtain ⟨_,p⟩ := xs.1
      obtain ⟨_,q⟩ := all.1
      exact ⟨_,by rw [Allow]; exact ⟨_,found,⟨lp,by simpa using lb⟩,_,hd,_,o,_,p,_,q,rfl⟩⟩
    · intro u s
      cases s with
      | elim other _ _ val alts bill =>
        cases found.symm.trans other
        obtain ⟨_,p,m⟩ := xs.2 val
        obtain ⟨_,q,n⟩ := all.2 alts
        exact ⟨_,by rw [Allow]; exact ⟨_,found,⟨lp,by simpa using lb⟩,_,hd,_,o,_,p,_,q,rfl⟩,
          Usage.add m (chargeLeast (n.bill bill))⟩
end

end Yuta.Typing
