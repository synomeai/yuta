import Yuta.Surface.Inputs

/-! The program-level argument, separated from the proof for a body
under its parameters. Only the declaration selected for this lookup
needs to be considered. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop} {θ θ₀ : SigMap} {c c₀ : Case}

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
  here : ∀ {θ c m v}, views θ c m v → v.vars = [] ∧ Here s M Plain θ v c
  names : ∀ {θ c m v x f}, views θ c m v → Names v x f → (x == "refl") = false ∧ isUpper x = false
  /-- The function that a name means was compared with the body that the source
  runs. For a name of another part, that part compared it (`θ'`), and the
  kernel's term and type are the same in both. The proofs that laws give are not
  compared, and are all `refl` here. A law whose body was not compared for
  another reason has no body in `all`. -/
  told : ∀ {θ c m v x f m' d b}, views θ c m v → Names v x f → Meaning.body all m x = some (m',d) → d.body = some b →
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map Surface.Param.name ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ hs p name u r, Here s M Plain θ' u c' ∧ enter hs p name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r


/-- The two conclusions of a comparison below the formal parameters. -/
def EntryResult (s : Sig) (M : Marks) (all : List Module) (m : String) (θ : SigMap)
    (xs : List String) (b : Syn) (a t : Expr) (K : Nat) : Prop :=
  (xs = [] → ∀ {J N o}, J+cost N < K → evalAt all N m [] b = some o →
    At s M all J o (θ.act t) (θ.act a)) ∧
  (xs ≠ [] → At s M all K (.fn m [] xs b) (θ.act t) (θ.act a))

variable {views : Views₀} {m x : String} {v : View} {f : FnInfo} {N J K : Nat}
  {p : Pos} {ts : List Syn} {w : Meaning.Val}

/-- A client can name a function without itself being a site where a
body was read. Only the destination needs an initial interpretation. -/
abbrev EntryFor (s : Sig) (M : Marks) (all : List Module) (views : Views₀)
    (θ : SigMap) (f : FnInfo) (m' : String) (d : FnDecl) (b : Syn) : Prop :=
    (∃ p, b = .name p "refl" [] ∧ "refl" ∉ d.params.map Surface.Param.name ∧ Ends s M d.params.length (θ.act f.ty)) ∨
    ∃ θ' c' own a whole, views θ' c' m' own ∧ IsTy s (One θ') Plain a ∧ Ev (θ.act f.ty) (θ'.act a) ∧ In Plain 0 whole ∧ Ev (θ.act (.global f.key)) (θ'.act whole) ∧
      ∃ hs p name u r, Here s M Plain θ' u c' ∧ enter hs p name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r

/-- This is the reduction to a complete entry, before choosing an
induction for its body. Each entry can use its own table. -/
theorem Program.byExport (P : Program s M all views)
    (names : (x == "refl") = false ∧ isUpper x = false)
    (told : ∀ {m' d b}, Meaning.body all m x = some (m',d) → d.body = some b →
      EntryFor s M all views θ f m' d b)
    (le : J+cost N ≤ K) (ev : evalAt all N m [] (.name p x ts) = some w)
    (prove : ∀ {home d b θ' c' own a whole hs pos name u r K'},
      Meaning.body all m x = some (home,d) → d.body = some b →
      views θ' c' home own → Here s M Plain θ' own c' → Here s M Plain θ' u c' →
      Here s M Plain θ' {own with vars := []} c' →
      IsTy s (One θ') Plain a → In Plain 0 whole →
      enter hs pos name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r →
      K' ≤ K →
      EntryResult s M all home θ' (d.params.map Surface.Param.name) b a whole K') :
    At s M all J w (θ.act (.global f.key)) (θ.act f.ty) := by

  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  have lt : cost N + 1 < cost (N+1) := by have := costStep N; have := Nat.zero_le (N*(cost N+1)); omega
  obtain ⟨n₁,n₂⟩ := names
  have l : local_ ([] : List (String × Meaning.Val)) x ts = none := by unfold local_; split <;> rfl
  rw [evalAt.eq_def] at ev
  dsimp only at ev
  rw [l] at ev
  dsimp only at ev
  rw [ite_eq_right (by simp [n₁]),ite_eq_right (by simp [n₂])] at ev
  obtain ⟨⟨m',d⟩,hb,ev⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨b,db,ev⟩ := Option.bind_eq_some_iff.mp ev
  rcases told hb db with ⟨p',rfl,ne,ends⟩ | ⟨θ',c',own,a,whole,vo,kf,eq,kw,ag,hs,p',name,u,r,Hu,q⟩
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

      exact Ends.at (fun e' => e (by simpa using e')) (by simpa using ends) ne rfl
  obtain ⟨none_,H₀⟩ := P.here vo
  have H₁ : Here s M Plain θ' {own with vars := []} c' := by
    have : {own with vars := []} = own := by rw [← none_]
    rw [this]; exact H₀
  have go := fun {K'} (bound : K' ≤ K) =>
    prove hb db vo H₀ Hu H₁ kf kw q bound
  refine At.conv ?_ ag eq
  split at ev
  · rename_i e
    exact (go (K' := J+cost N+1) (by omega)).1 (by rw [List.isEmpty_iff.mp e]; rfl) (by omega) ev
  · rename_i e
    cases ev

    exact (go (K' := J) (by omega)).2 fun e' => e (by simpa using e')


/-- This is the reduction to a complete entry, before choosing an
induction for its body. Each entry can use its own table. -/
theorem Program.byEntry (P : Program s M all views) (vw : views θ c m v) (nm : Names v x f)
    (le : J+cost N ≤ K) (ev : evalAt all N m [] (.name p x ts) = some w)
    (prove : ∀ {home d b θ' c' own a whole hs pos name u r K'},
      Meaning.body all m x = some (home,d) → d.body = some b →
      views θ' c' home own → Here s M Plain θ' own c' → Here s M Plain θ' u c' →
      Here s M Plain θ' {own with vars := []} c' →
      IsTy s (One θ') Plain a → In Plain 0 whole →
      enter hs pos name own b (d.params.map Surface.Param.name) a whole [] u c' = .ok r →
      K' ≤ K →
      EntryResult s M all home θ' (d.params.map Surface.Param.name) b a whole K') :
    At s M all J w (θ.act (.global f.key)) (θ.act f.ty) :=
  P.byExport (P.names vw nm) (fun hb db => P.told vw nm hb db) le ev prove

/-- The remaining body theorem, in the form used by the existing
declaration proof. All program-level recursion is below this interface. -/
def Entries (s : Sig) (M : Marks) (all : List Module) : Prop :=
  ∀ {θ₀ c₀ hs p name own m b}, Here s M Plain θ₀ own c₀ →
    ∀ {xs a t vars u c L θ ρ K y}, (∀ J, J < K → Knows s M all m J θ₀ own) → Ext Plain θ₀ θ → Here s M L θ u c → Here s M L θ {own with vars} c →
      IsTy s (One θ) L a → In L 0 t → enter hs p name own b xs a t vars u c = .ok y → Env s M all K θ ρ vars →
      (xs = [] → ∀ {J N o}, J+cost N < K → evalAt all N m ρ b = some o → At s M all J o (θ.act t) (θ.act a)) ∧
      (xs ≠ [] → At s M all K (.fn m ρ xs b) (θ.act t) (θ.act a))

theorem entriesOfBodies (bodies : BodyRule s M all (fun _ _ _ => True)) : Entries s M all := by
  intro θ₀ c₀ hs p name own m b H₀ xs
  induction xs with
  | nil =>
    intro a t vars u c L θ ρ K y kn ext Hu H ka kt q E
    refine ⟨fun _ J N o lt ev => ?_,fun e => (e rfl).elim⟩
    have q : everywhere 256 (sameBody hs p name b a t) {own with vars} c = .ok y := q
    have S : Sees s M all m (J+cost N) θ {own with vars} ρ :=
      ⟨E.down (Nat.le_of_lt lt),show Knows s M all m (J+cost N) θ own from Knows.on H₀ ext (kn _ lt)⟩
    exact bodies H ka kt q trivial S ev
  | cons n₁ xs ih =>
    intro a t vars u c L θ ρ K y kn ext Hu H ka kt q E
    refine ⟨fun e => (by cases e),fun _ => ?_⟩
    unfold enter at q
    obtain ⟨a',d,run,nextRun⟩ := runBind.mp q
    obtain ⟨eq,ka'⟩ := Hu.made.settles run ka.live
    subst d
    have ea := Hu.good.settles run
    split at nextRun
    · rename_i k₁ m₁ X B
      obtain ⟨gk,_,p₁,q₁⟩ := runBind.mp nextRun
      rw [runFresh] at p₁; cases p₁
      refine At.conv ?_ (.refl _) ea
      have ty := (ka.mean θ rfl).conv ea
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
      have H₁ := H.more ka'.1 sh j
      have tB : (SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u'] (θ.act B) := by
        rw [SigMap.actSub (H₁.good.right.names.closed),List.map_cons,List.map_nil,at_,x.act ka'.2]
      have added := H₁.bind n₁ (u := .global (freshName c.next)) (a := X)
        (.inr rfl) (ka'.1.mono sub) (by rw [at_,x.act ka'.1]; exact j)
      have next := fun {K'} (kn' : ∀ J, J < K' → Knows s M all m J θ₀ own) (le : K' ≤ J+cost N) => ih (K := K') (ρ := (n₁,w)::ρ) kn' (ext.trans x H.made.plain) (Hu.more ka'.1 sh j) added
        ⟨In.subst (xs := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
        (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩) q₁
        (.cons (by rw [at_,x.act ka'.1]; exact wj.down le) ((E.down (Nat.le_trans le (Nat.le_of_lt lt))).on x H.made.vars))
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
    · cases nextRun


theorem Program.knowsFrom (P : Program s M all views) (entries : Entries s M all) :
    ∀ K {θ c m v}, views θ c m v → Knows s M all m K θ v := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro θ c m v vw x f nm
    refine ⟨(P.names vw nm).1,fun p ts N J w le ev => P.byEntry vw nm le ev ?_⟩
    intro home d b θ' c' own a whole hs pos name u r K' _ _ vo H₀ Hu H ka kt q bound
    exact entries H₀ (K := K') (ρ := []) (fun I l => ih I (by omega) vo)
      (.refl _ _) Hu H ka kt q .nil

theorem Program.rightFromBodies (P : Program s M all views)
    (proof : BodyRule s M all (fun _ _ _ => True)) (vw : views θ c m v) (nm : Names v x f)
    (ev : evalAt all N m [] (.name p x ts) = some w) (K : Nat) :
    At s M all K w (θ.act (.global f.key)) (θ.act f.ty) :=
  (P.knowsFrom (entriesOfBodies proof) (K+cost N) vw x f nm).2 p ts N K w (Nat.le_refl _) ev

#print axioms entriesOfBodies
#print axioms Program.rightFromBodies
#print axioms Program.knowsFrom
#print axioms Program.byEntry
end Surface.Reread
