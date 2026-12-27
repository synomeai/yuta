import research.Right.Bind

/-! A second, structural comparison for functions in result position.
A lambda consumes its parameters in the current environment. A constructor
exposes its fields, including indices, in telescope order. At a leaf we use
the existing case splitter, with no outstanding function variables. -/
namespace Right.Direct
open Surface Surface.Reread
open UK2 (Expr Ctx Field)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ty Shut Ev)
open Meaning (evalAt applyAt)

def fieldsOK (test : Test) (own : View) (c : Case) (vs : Locals) :
    List Expr → Ctx → List Syn → List Expr → Bool
  | _, [], [], [] => true
  | seen, b::bs, x::xs, y::ys =>
    test own c vs [] x (UK2.subst seen b.ty) y && fieldsOK test own c vs (y::seen) bs xs ys
  | _, _, _, _ => false

def ctorOK (test : Test) (own : View) (c : Case) (vs : Locals)
    (cn : String) (ts xs : List Syn) (a t : Expr) : Bool :=
  let v := {own with vars := vs}
  isUpper cn && (Meaning.local_ vs cn ts).isNone &&
    !special "absurd" cn ts xs && !special "inject" cn ts xs &&
    match settle a v c, settle t v c with
    | .ok (.fam k _,_), .ok (.intro k' j ys,_) =>
      k == k' && own.w.insts.any (fun i => i.family == k && i.ctors.contains (cn,j)) &&
      match c.env.families.lookup k with
      | some (_,f) => match f.rows[j]? with
        | some row => fieldsOK test own c vs [] (row.fields.map (Field.binding k)) xs ys
        | none => false
      | none => false
    | _,_ => false

/-- A leaf can also close immediately, even when it contains lambdas.
An error (in particular, never) is not a successful leaf here. -/
def immediate (v : View) (c : Case) (b : Syn) (a t : Expr) : Bool :=
  match Reread.check deep b a v c with
  | .ok (r,d) => d.waiting.isEmpty && match equalAt deep a t r v d with
    | .ok (yes,_) => yes
    | _ => false
  | _ => false

/-- Fuel bounds the depth of the extra comparison only. No source
evaluation, enumeration of arguments or test of semantic equality. -/
def route : Nat → Test
  | 0 => fun _ _ _ _ _ _ _ => false
  | n+1 => fun own c vs xs b a t =>
    if noFn b then (enter b.pos "" own b xs a t vs own c).isOk else
    match xs with
    | x::rest => match settle a own c with
      | .ok (.pi _ _ X B,_) =>
        let u := Expr.global (freshName c.next)
        route n own (c.more X) ((x,u,X)::vs) rest b (UK2.subst [u] B) (.app t u)
      | _ => false
    | [] => if immediate {own with vars := vs} c b a t then true else
      if bindOK (route n) own c vs a t b then true else match b with
      | .lam _ ps body => route n own c vs (ps.map Meaning.paramName) body a t
      | .call _ (.name _ cn ts) args => ctorOK (route n) own c vs cn ts args a t
      | _ => false

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop} {θ θ₀ : SigMap}
  {c c₀ : Case} {own : View} {m : String} {vs : Locals} {ρ : List (String × Meaning.Val)} {K : Nat}

section
variable {test : Test} (ih : Sound test s M all m θ₀ own)
  (kn : ∀ J, J < K → Knows s M all m J θ₀ own) (ext : Ext Plain θ₀ θ)
  (Hu : Here s M L θ own c) (H : Here s M L θ {own with vars := vs} c)
  (st : c.waiting = []) (E : Env s M all K θ ρ vs)
include ih kn ext Hu H st E

theorem fieldsSound {J N} (lt : J + cost N < K) :
    ∀ {seen bs xs ys ws}, IsTele s (One θ) L seen bs → AreVals s (One θ) L seen bs ys →
    fieldsOK test own c vs seen bs xs ys = true → xs.mapM (evalAt all N m ρ) = some ws →
    Ats s M all J ws (seen.map θ.act) (bs.map θ.binder) (ys.map θ.act) := by
  intro seen bs
  induction bs generalizing seen with
  | nil =>
    intro xs ys ws _ _ q ev
    cases xs <;> cases ys <;> try cases q
    cases ev; exact .nil
  | cons b bs rec_ =>
    intro xs ys ws tele vals q ev
    cases xs with
    | nil => simp [fieldsOK] at q
    | cons x xs =>
      cases ys with
      | nil => simp [fieldsOK] at q
      | cons y ys =>
        rw [fieldsOK,Bool.and_eq_true] at q
        rw [List.mapM_cons] at ev
        obtain ⟨w,e,r⟩ := Option.bind_eq_some_iff.mp ev
        obtain ⟨_,es,r⟩ := Option.bind_eq_some_iff.mp r
        cases r
        have j := vals.head H.closed tele
        refine Ats.cons ?_ (rec_ (tele.tail H.closed j) vals.tail q.2 es)
        rw [← actHead (H.closed θ rfl)]
        exact (ih kn ext Hu H st j q.1 E).1 rfl lt e

theorem ctorSound (D : Declared s) (full : s.holes = []) {a t cn ts xs p p' J N o}
    (i : Is s (One θ) L t a) (q : ctorOK test own c vs cn ts xs a t = true)
    (lt : J + cost N < K) (ev : evalAt all N m ρ (.call p (.name p' cn ts) xs) = some o) :
    At s M all J o (θ.act t) (θ.act a) := by
  unfold ctorOK at q
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at q
  obtain ⟨⟨⟨⟨up,loc⟩,ab⟩,inj⟩,q⟩ := q
  have z : Meaning.local_ ρ cn ts = none := by
    unfold Meaning.local_ at *
    split <;> rename_i h
    · rw [ite_eq_left h] at loc
      rcases E.found (x := cn) with ⟨l,_⟩ | ⟨_,_,_,_,r,_⟩
      · exact l
      · rw [r] at loc; cases loc
    · rfl
  cases N with
  | zero => cases ev
  | succ N =>
    rw [evalAt.eq_def] at ev
    simp only [z,Option.isNone_none,Bool.true_and,ab,inj,up,Bool.false_eq_true,↓reduceIte] at ev
    obtain ⟨ws,es,ev⟩ := Option.bind_eq_some_iff.mp ev
    cases ev
    split at q
    · rename_i k ix d k' j ys d' qa qt
      obtain ⟨_,ka,ea⟩ := H.settles qa i.type
      obtain ⟨_,kt,et⟩ := H.settles qt i.live
      simp only [Bool.and_eq_true] at q
      obtain ⟨⟨eq,mem⟩,q⟩ := q
      have eq := eq_of_beq eq
      subst k'
      obtain ⟨inst,mi,r⟩ := List.any_eq_true.mp mem
      simp only [Bool.and_eq_true] at r; obtain ⟨fam,tag⟩ := r
      have fam := eq_of_beq fam
      subst k
      have tag := List.contains_iff_mem.mp tag
      have shown := instShown H.made (i := inst) mi (by intro e; rw [e] at tag; cases tag)
      split at q
      · rename_i b f look
        split at q
        · rename_i row hr
          have i' := (i.one ka ea).even kt (fun _ e => by cases e; exact et)
          have tele := rowTele D full (P := One θ) H.made look shown hr
          have vals := AreVals.on tele (fieldsOf D full look shown hr (i'.on toNow)) H.toOne
          have A := fieldsSound ih kn ext Hu H st E (Nat.lt_of_le_of_lt
            (Nat.add_le_add_left (costMono (Nat.le_succ N)) J) lt) (tele.on H.toOne) vals q es
          obtain ⟨g,S⟩ := H.good.right.tables _ _ _ look
          obtain ⟨_,rg,fe,_⟩ := S.tag shown hr
          refine At.conv ?_ et ea
          rw [actIntro,actFam]
          exact .con (H.marked.names _ mi _ _ tag) S.found rg (S.size shown)
            (Rels.retype (F := Gives s M all J) givesConv A fe.symm) (S.size shown)
        · cases q
      · cases q
    · cases q
end

section
variable (D : Declared s) (full : s.holes = [])
include D full

theorem immediateSound {b a t v J N o}
    (H : Here s M L θ v c) (i : Is s (One θ) L t a) (q : immediate v c b a t = true)
    (S : Sees s M all m (J+cost N) θ v ρ) (ev : evalAt all N m ρ b = some o) :
    At s M all J o (θ.act t) (θ.act a) := by
  unfold immediate at q
  split at q
  · rename_i r d read
    simp only [Bool.and_eq_true,List.isEmpty_iff] at q
    obtain ⟨z,q⟩ := q
    split at q
    · rename_i yes e eq
      subst yes
      have H' := H.on ((keep deep).check _ _ _ _ _ _ read)
      have j := ValueIs.at ((reads D full deep).check _ _ H.made (i.ty.on toNow)) H i.type read z
      exact ((speaks D full deep).check H i.ty read z S ev).meets
        (equalAtSame z eq H'.made H'.good i.live j.live i.type (i.ty.mean θ rfl))
    · cases q
  · cases q

/-- At each parameter we extend the interpretation with the *actual*
related argument. The captured environment is transported to that extension.
A lambda encountered in the result reuses the very same argument rule. -/
theorem routeSound (H₀ : Here s M Plain θ₀ own c₀) (n : Nat) :
    Sound (route n) s M all m θ₀ own := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q; cases q
  | succ n ih =>
    intro xs b a t vars c L θ ρ K kn ext Hu H still i q E
    simp only [route] at q
    split at q
    · rename_i no
      cases he : enter b.pos "" own b xs a t vars own c with
      | error => rw [he] at q; cases q
      | ok y =>
        exact entered D full H₀ (fun _ _ _ _ _ _ => Calm.rests no _ _)
          kn ext Hu H still i.ty i.live he E
    cases xs with
    | nil =>
      refine ⟨fun _ J N o lt ev => ?_,fun e => (e rfl).elim⟩
      dsimp only at q
      split at q
      · rename_i q₀
        exact immediateSound D full H i q₀
          ⟨E.down (Nat.le_of_lt lt),show Knows s M all m (J+cost N) θ own from Knows.on H₀ ext (kn _ lt)⟩ ev
      split at q
      · rename_i qb
        exact bindSound D full H₀ ih kn ext Hu H still E i qb lt ev
      split at q
      · rename_i p ps body _
        cases N with
        | zero => cases ev
        | succ N =>
          rw [evalAt.eq_def] at ev
          dsimp only at ev
          have k := ih kn ext Hu H still i q E
          split at ev
          · rename_i z
            exact k.1 (by rw [List.isEmpty_iff.mp z]; rfl)
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left (costMono (Nat.le_succ N)) J) lt) ev
          · rename_i ne
            cases ev
            exact (k.2 (by simpa using ne)).down (by omega)
      · exact ctorSound ih kn ext Hu H still E D full i q lt ev
      · cases q
    | cons n₁ xs =>
      refine ⟨fun e => (by cases e),fun _ => ?_⟩
      dsimp only at q
      split at q
      · rename_i k₁ m₁ X B d qa
        have ka := i.ty
        have kt := i.live
        obtain ⟨_,ka',ea⟩ := Hu.settles qa ka.live
        have kP := ka.one ka' ea
        obtain ⟨kX,_⟩ := kP.dom H.closed
        refine At.conv ?_ (.refl _) ea
        have el := (i.one ka' ea).mean θ rfl
        have eP : θ.act (.pi k₁ m₁ X B) = .pi k₁ m₁ (θ.act X) (θ.act B) := by rw [SigMap.act]
        rw [eP] at el ⊢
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
        have next := fun {K'} (kn' : ∀ J, J < K' → Knows s M all m J θ₀ own) (le : K' ≤ J+cost N) => ih (K := K') (xs := xs) (b := b) (a := UK2.subst [.global (freshName c.next)] B) (t := .app t (.global (freshName c.next))) (ρ := (n₁,w)::ρ) kn' (ext.trans x H.made.plain) (Hu.more kX.live sh j) (H₁.within vs) still
          ⟨⟨kt.mono sub,.inr rfl⟩,liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,
            fun _ e => by
              cases e
              rw [tB,SigMap.act,at_,x.act kt]
              exact el.app j⟩ q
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
end
#print axioms routeSound
end Right.Direct
