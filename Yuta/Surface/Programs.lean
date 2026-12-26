import Yuta.Surface.Spoken

/-! **A program that was compared does what its source says.** The functions of
a program use each other, so nothing is known of one alone. The relation of
values counts down, and running a call costs something, so what a function
needs of the others is needed for less (`Program.knows`). Termination is not
used: where the source gives a value, the kernel term is that value. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev)
open Meaning (evalAt applyAt local_)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop} {θ θ₀ : SigMap} {c c₀ : Case}

/-- What is equal at every argument has the same values. -/
theorem At.meets {A l r} (h : Meets s A l r) : ∀ {K w}, At s M all K w r A → At s M all K w l A := by
  induction h with
  | same e => exact fun j => j.conv e (.refl _)
  | each e _ ih =>
    intro K w j
    have j := j.conv (.refl _) e.symm
    refine At.conv ?_ (.refl _) e
    rcases j.ofPi with ⟨rfl,p⟩ | ⟨_,_,_,_,rfl⟩
    · exact .proof p
    · rw [At.eq]
      refine .fn (.refl _) fun {k' m' X B} e' J n lt w u r sh i a ap => ?_
      obtain ⟨eX,eB⟩ := e'.ofPi
      have i' := i.conv eX.symm
      exact (ih u sh i' (j.app lt sh i' (a.conv (.refl _) eX) ap)).conv (.refl _) (eB.inst (.refl _)).symm

/-- A type whose values, given `n` arguments, are proofs. -/
def Ends (s : Sig) (M : Marks) : Nat → Expr → Prop
  | 0,A => Proofs s M A
  | n+1,A => ∃ k m X B, Ev A (.pi k m X B) ∧ ∀ u, Shut u → El s.fams u X → Ends s M n (UK2.subst [u] B)
theorem Ends.conv : ∀ {n A B}, Ends s M n A → Ev B A → Ends s M n B
  | 0,_,_,h,e => Proofs.conv h e
  | _+1,_,_,⟨k,m,X,B,e',f⟩,e => ⟨k,m,X,B,e.trans e',f⟩

/-- `refl` is a value of such a type, whatever the kernel's proof is. -/
theorem Ends.at {m p} : ∀ {xs ρ A t K}, xs ≠ [] → Ends s M xs.length A → "refl" ∉ xs → local_ ρ "refl" [] = none → At s M all K (.fn m ρ xs (.name p "refl" [])) t A
  | [],_,_,_,_,n,_,_,_ => (n rfl).elim
  | x::xs,ρ,A,t,K,_,⟨k,m',X,B,e,f⟩,ne,l => by
    refine At.conv ?_ (.refl _) e
    rw [At.eq]
    refine .fn (.refl _) fun {k' m'' X' B'} e' J N lt w u r sh i a ap => ?_
    obtain ⟨eX,eB⟩ := e'.ofPi
    have l' : local_ ((x,w)::ρ) "refl" [] = none := by
      have : ("refl" == x) = false := by simp only [beq_eq_false_iff_ne]; intro h; subst h; exact ne (.head _)
      simpa [local_,List.lookup,this] using l
    have f' := (f u sh (i.conv eX.symm)).conv (eB.inst (.refl _)).symm
    cases N with
    | zero => simp [applyAt] at ap
    | succ N =>
      rw [applyAt.eq_def] at ap
      dsimp only at ap
      split at ap
      · rename_i e; cases e
      · rename_i e; cases e
        obtain ⟨g,p,q⟩ := Option.bind_eq_some_iff.mp ap
        rw [applyNil] at q; cases q
        cases N with
        | zero => simp [evalAt] at p
        | succ N =>
          rw [evalAt.eq_def] at p
          dsimp only at p
          rw [l'] at p
          cases p
          exact .proof f'
      · rename_i no e; cases e
        rw [applyNil] at ap; cases ap
        exact Ends.at no f' (fun h => ne (.tail _ h)) l'

/-- Which modules were read, how, and with what in the kernel. `views θ c m v`
says that `v` is how the module `m` was read from the case `c`, and that `θ`
gives the names of that reading their terms. A program that was read as a whole
has one `θ`. One that was put together from parts has one for each part. -/
abbrev Views₀ := SigMap → Case → String → View → Prop

/-- A program as it was compared. -/
structure Program (s : Sig) (M : Marks) (all : List Module) (views : Views₀) : Prop where
  here : ∀ {θ c m v}, views θ c m v → c.waiting = [] ∧ v.vars = [] ∧ Here s M Plain θ v c
  names : ∀ {θ c m v x f}, views θ c m v → Names v x f → (x == "refl") = false ∧ isUpper x = false
  /-- The function that a name means was compared with the body that the source
  runs. For a name of another part, that part compared it (`θ'`), and the
  kernel's term and type are the same in both. The proofs that laws give are not
  compared, and are all `refl` here. A law whose body was not compared for
  another reason has no body in `all`. The last clause leaves out bodies in which
  a `fn(...)` still waits for its argument. It holds for every body without
  `fn(...)` (`Calm.rests`). -/
  told : ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f → Meaning.body all m x = some (m',d) → d.body = some b →
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map nameOf ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ p name u r, Here s M Plain θ' u c' ∧ enter p name own b (d.params.map nameOf) a whole [] u c' = .ok r ∧
      ∀ vars a t e y, everywhere 256 (sameBody p name b a t) {own with vars} e = .ok y → Rests s {own with vars} b a

section
variable (D : Declared s) (full : s.holes = [])
include D full
/-- Below its parameters, a function that was compared says what the source says. -/
theorem entered {p name own m b} (H₀ : Here s M Plain θ₀ own c₀)
    (rest : ∀ vars a t e y, everywhere 256 (sameBody p name b a t) {own with vars} e = .ok y → Rests s {own with vars} b a) :
    ∀ {xs a t vars u c L θ ρ K y}, (∀ J, J < K → Knows s M all m J θ₀ own) → Ext Plain θ₀ θ → Here s M L θ u c → Here s M L θ {own with vars} c → c.waiting = [] →
      IsTy s (One θ) L a → In L 0 t → enter p name own b xs a t vars u c = .ok y → Env s M all K θ ρ vars →
      (xs = [] → ∀ {J N o}, J+cost N < K → evalAt all N m ρ b = some o → At s M all J o (θ.act t) (θ.act a)) ∧
      (xs ≠ [] → At s M all K (.fn m ρ xs b) (θ.act t) (θ.act a)) := by
  intro xs
  induction xs with
  | nil =>
    intro a t vars u c L θ ρ K y kn ext Hu H still ka kt q E
    refine ⟨fun _ J N o lt ev => ?_,fun e => (e rfl).elim⟩
    have q : everywhere 256 (sameBody p name b a t) {own with vars} c = .ok y := q
    obtain ⟨e,r,d,L',θ',q',z,w,x,m',g',fams,meets⟩ := compared D full q still H.made H.good kt ka.live (ka.mean θ rfl) (rest _ _ _ _ _ q)
    have H' : Here s M L' θ' {own with vars} e := ⟨m',g',by rw [fams]; exact H.marked.on x.fam⟩
    have k' : IsTy s (One θ') L' a := ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
    have S : Sees s M all m (J+cost N) θ {own with vars} ρ := ⟨E.down (Nat.le_of_lt lt),show Knows s M all m (J+cost N) θ own from Knows.on H₀ ext (kn _ lt)⟩
    have j := (speaks D full deep).check H' k' q' z (S.on H x) ev
    rw [x.act ka.live] at j
    exact j.meets meets
  | cons n₁ xs ih =>
    intro a t vars u c L θ ρ K y kn ext Hu H still ka kt q E
    refine ⟨fun e => (by cases e),fun _ => ?_⟩
    unfold enter at q
    obtain ⟨a',ka',ea,q⟩ := settleAt_ Hu ka.live q
    split at q
    · rename_i k₁ m₁ X B
      obtain ⟨gk,_,p₁,q₁⟩ := runBind.mp q
      rw [runFresh] at p₁; cases p₁
      have kP := ka.one ka' ea
      obtain ⟨kX,_⟩ := kP.dom H.closed
      refine At.conv ?_ (.refl _) ea
      have ty := kP.mean θ rfl
      have eP : θ.act (.pi k₁ m₁ X B) = .pi k₁ m₁ (θ.act X) (θ.act B) := by rw [SigMap.act]
      rw [eP] at ty ⊢
      rw [At.eq]
      refine .fn (.refl _) fun {k' m' X' B'} e J N lt w u' r sh j wj ap => ?_
      obtain ⟨eX,eB⟩ := e.ofPi
      have j := j.conv eX.symm
      have wj := wj.conv (.refl _) eX
      have x := extSet H.made θ u'
      have at_ : (SigMap.set θ (freshName c.next) u').act (.global (freshName c.next)) = u' := by rw [SigMap.act,setHere]
      have sub : ∀ k, L k → More L c k := fun _ => .inl
      have H₁ := H.more kX.live sh j
      have tB : (SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u'] (θ.act B) := by
        rw [SigMap.actSub (H₁.closed _ rfl),List.map_cons,List.map_nil,at_,x.act ka'.2]
      have vs : Vars s (One (SigMap.set θ (freshName c.next) u')) (More L c) [(n₁,.global (freshName c.next),X)] :=
        oneVar ⟨.inr rfl,kX.live.mono sub,fun _ e => by cases e; rw [at_,x.act kX.live]; exact j⟩
      have next := fun {K'} (kn' : ∀ J, J < K' → Knows s M all m J θ₀ own) (le : K' ≤ J+cost N) => ih (K := K') (ρ := (n₁,w)::ρ) kn' (ext.trans x H.made.plain) (Hu.more kX.live sh j) (H₁.within vs) still
        ⟨liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
        (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩) q₁
        (.cons (by rw [at_,x.act kX.live]; exact wj.down le) ((E.down (Nat.le_trans le (Nat.le_of_lt lt))).on x H.made.vars))
      have done : At s M all J r ((SigMap.set θ (freshName c.next) u').act (.app t (.global (freshName c.next)))) ((SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B)) := by
        cases N with
        | zero => simp [applyAt] at ap
        | succ N =>
          have le : cost N < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
          rw [applyAt.eq_def] at ap
          dsimp only at ap
          split at ap
          · rename_i e; cases e
          · rename_i e; cases e
            obtain ⟨g₂,p,q⟩ := Option.bind_eq_some_iff.mp ap
            rw [applyNil] at q; cases q
            exact (next (fun I l => kn I (by omega)) (Nat.le_refl _)).1 rfl (by omega) p
          · rename_i no e; cases e
            rw [applyNil] at ap; cases ap
            exact (next (K' := J) (fun I l => kn I (by omega)) (by omega)).2 no
      rw [tB] at done
      refine done.conv ?_ (eB.inst (.refl _)).symm
      have : (SigMap.set θ (freshName c.next) u').act (.app t (.global (freshName c.next))) = .app (θ.act t) u' := by
        rw [SigMap.act,at_,x.act kt]
      rw [this]; exact .refl _
    · cases q

/-- **Every function of a program that was compared is what the source says**, for calls of any cost. -/
theorem Program.knows {views} (P : Program s M all views) : ∀ K {θ c m v}, views θ c m v → Knows s M all m K θ v := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro θ c m v vw x f nm
    refine ⟨(P.names vw nm).1,fun p ts N J w le ev => ?_⟩
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
    have lt : cost N + 1 < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
    obtain ⟨n₁,n₂⟩ := P.names vw nm
    have l : Meaning.local_ ([] : List (String × Meaning.Val)) x ts = none := by unfold Meaning.local_; split <;> rfl
    rw [evalAt.eq_def] at ev
    dsimp only at ev
    rw [l] at ev
    dsimp only at ev
    rw [ite_eq_right (by simp [n₁]),ite_eq_right (by simp [n₂])] at ev
    obtain ⟨⟨m',d⟩,hb,ev⟩ := boundOption ev
    obtain ⟨b,db,ev⟩ := boundOption ev
    have names : d.params.map nameOf = d.params.map Meaning.paramName := List.map_congr_left fun a _ => nameParam a
    rcases P.told vw nm hb db with ⟨p',rfl,ne,ends⟩ | ⟨θ',c',own,a,whole,vo,kf,eq,kw,ag,p',name,u,r,Hu,q,rest⟩
    · split at ev
      · rename_i e
        rw [List.isEmpty_iff.mp e] at ends
        cases N with
        | zero => simp [evalAt] at ev
        | succ N =>
          rw [evalAt.eq_def] at ev
          cases ev
          exact .proof ends
      · rename_i e
        cases ev
        rw [← names]
        exact Ends.at (fun e' => e (by simpa using e')) (by simpa using ends) ne rfl
    obtain ⟨still,none_,H₀⟩ := P.here vo
    have H₁ : Here s M Plain θ' {own with vars := []} c' := by
      have : {own with vars := []} = own := by rw [← none_]
      rw [this]; exact H₀
    have go := fun {K'} (le : K' ≤ K) => entered D full H₀ rest (K := K') (ρ := []) (fun I l => ih I (by omega) vo) (.refl _ _) Hu H₁ still kf kw q .nil
    refine At.conv ?_ ag eq
    split at ev
    · rename_i e
      exact (go (K' := J+cost N+1) (by omega)).1 (by rw [List.isEmpty_iff.mp e]; rfl) (by omega) ev
    · rename_i e
      cases ev
      rw [← names]
      exact (go (K' := J) (by omega)).2 fun e' => e (by simpa using e')

/-- **The kernel function that a name means is the value that the source gives
to the name**, for calls of any cost. -/
theorem Program.right {views} (P : Program s M all views) {m v x f p ts N w} (vw : views θ c m v) (nm : Names v x f) (ev : evalAt all N m [] (.name p x ts) = some w) (K) :
    At s M all K w (θ.act (.global f.key)) (θ.act f.ty) := (P.knows D full (K+cost N) vw x f nm).2 p ts N K w (Nat.le_refl _) ev

/-- A function without parameters whose body was compared: in a case that is
good for the constants, its kernel term is what was read. -/
theorem Program.compared {views} (P : Program s M all views) {m v x f m' g b} (vw : views θ c m v) (nm : Names v x f)
    (hb : Meaning.body all m x = some (m',g)) (db : g.body = some b) (none_ : g.params = []) (no : ∀ p, b ≠ .name p "refl" []) :
    ∃ own a whole e r d L' θ₀ c₀ θ', views θ₀ c₀ m' own ∧ Ev (θ.act (.global f.key)) (θ₀.act whole) ∧ Ev (θ.act f.ty) (θ₀.act a) ∧ check deep b a own e = .ok (r,d) ∧ d.waiting = [] ∧
      Ext Plain θ₀ θ' ∧ Good L' θ' s own e ∧ Meets s (θ₀.act a) (θ₀.act whole) (θ'.act r) := by
  rcases P.told vw nm hb db with ⟨p,e,_⟩ | ⟨θ₀,c₀,own,a,whole,vo,kf,eq,kw,ag,p,name,u,y,_,q,rest⟩
  · exact (no p e).elim
  obtain ⟨still,z,H⟩ := P.here vo
  rw [none_] at q
  have q : everywhere 256 (sameBody p name b a whole) {own with vars := []} c₀ = .ok y := q
  have same : {own with vars := []} = own := by rw [← z]
  have rest := rest _ _ _ _ _ q
  rw [same] at q rest
  obtain ⟨e,r,d,L',θ',h,b,_,x,_,g,_,meets⟩ := Reread.compared D full q still H.made H.good kw kf.live (kf.mean θ₀ rfl) rest
  exact ⟨own,a,whole,e,r,d,L',θ₀,c₀,θ',vo,ag,eq,h,b,x,g,meets⟩
end
#print axioms Program.right
end Surface.Reread
