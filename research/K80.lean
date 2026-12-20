import research.OpenBoundary
import research.K77Linear

namespace Research.K80
open K76 OpenBoundary Yuta.K7 Yuta.K1 Yuta.Mixed
variable {I : Type} {J K L : Interface I} {i : I} {V U : I → Type} {n m : Nat}

abbrev Cost (J : Interface I) (n : Nat) :=
  ∀ {i} (c : J.Cmd i), J.Reply c → Demand n

def nilD : Demand n := fun _ => 0
def plus (x y : Demand n) : Demand n := fun j => x j + y j
theorem leftId (x : Demand n) : plus nilD x = x := by funext j; exact Rig.za _
theorem rightId (x : Demand n) : plus x nilD = x := by
  funext j; exact (Rig.ac _ _).trans (Rig.za _)
theorem assoc (x y z : Demand n) : plus (plus x y) z = plus x (plus y z) := by
  funext j; exact Rig.aa _ _ _
theorem comm (x y : Demand n) : plus x y = plus y x := by funext j; exact Rig.ac _ _

-- Replacement is acceptable exactly when no legal remaining use is lost.
def Ref (G : Env n) (u v : Demand n) :=
  ∀ rest, OK G (plus u rest) → OK G (plus v rest)
theorem refl (G : Env n) (u : Demand n) : Ref G u u := fun _ h => h
theorem trans (h : Ref G u v) (k : Ref G v w) : Ref G u w := fun r ok => k r (h r ok)
theorem addRef {G : Env n} {x y a b : Demand n} (h : Ref G x y) (k : Ref G a b) :
    Ref G (plus x a) (plus y b) := by
  intro r ok
  rw [assoc] at ok ⊢
  have mid := h _ ok
  rw [← assoc,comm y,assoc] at mid ⊢
  exact k _ mid

-- No undisclosed capture, even for erased exclusive resources.
theorem hidden (G : Env n) (v : Demand n) : Ref G nilD v ↔ Free G v := by
  constructor
  · intro h i c
    have ok : OK G (hi ∘ G) := ⟨bounds G,fun _ _ => Nat.le_refl _⟩
    have d := h (hi ∘ G) (by rwa [leftId])
    rw [comm] at d
    exact room _ _ (d.2 i c)
  · intro f r ok
    rw [leftId] at ok
    have z := (repeat_iff ..).mpr f r ok 1
    rw [comm]
    simp only [Rig.om] at z; exact z

-- All syntactic response paths. An empty reply type is rejected: it
-- cannot discharge a linear obligation by leaving the continuation stuck.
def Every {i : I} (a : Cost J n) (P : ∀ j, V j → Demand n → Prop) :
    Comp J V i → Prop
  | .ret x => P _ x nilD
  | .ask c k => Nonempty (J.Reply c) ∧ ∀ r,
    Every a (fun j x d => P j x (plus (a c r) d)) (k r)

theorem weaken (a : Cost J n) (p : Comp J V i) {P Q : ∀ j, V j → Demand n → Prop}
    (h : Every a P p) (w : ∀ j x d, P j x d → Q j x d) : Every a Q p := by
  induction p generalizing P Q with
  | ret => exact w _ _ _ h
  | ask c k ih => exact ⟨h.1,fun r => ih r (h.2 r) (fun j x d => w j x _)⟩

theorem seq (a : Cost J n) (p : Comp J V i) (k : ∀ j, V j → Comp J U j)
    (P : ∀ j, U j → Demand n → Prop) :
    Every a P (K76.bind p k) ↔
      Every a (fun j x d => Every a (fun l y e => P l y (plus d e)) (k j x)) p := by
  induction p generalizing P with
  | ret => simp only [K76.bind,Every,leftId]
  | ask c cont ih => simp only [K76.bind,Every,ih,assoc]

-- A definition at operation granularity; it quantifies over no clients.
def Match (R : Demand n → Demand m → Prop) (a : Cost J n) (b : Cost K m)
    (f : Expansion J K) :=
  ∀ i (c : J.Cmd i), Every b (fun _ ans d =>
    match ans with | .done r => R (a c r) d) (f c)

structure Compatible (R : Demand n → Demand m → Prop) : Prop where
  empty : R nilD nilD
  add : ∀ {u v x y}, R u v → R x y → R (plus u x) (plus v y)

theorem lift {R : Demand n → Demand m → Prop} {a : Cost J n} {b : Cost K m}
    {f : Expansion J K} (law : Compatible R) (ok : Match R a b f)
    (p : Comp J V i) (P : ∀ j, V j → Demand n → Prop) (Q : ∀ j, V j → Demand m → Prop)
    (endOK : ∀ j x d e, R d e → P j x d → Q j x e) (src : Every a P p) :
    Every b Q (expand f p) := by
  induction p generalizing P Q with
  | ret => exact endOK _ _ _ _ law.empty src
  | ask c k ih =>
    rw [expand,seq]
    apply weaken b _ (ok _ c)
    intro j ans d step
    cases ans with
    | done r =>
      exact ih r _ _ (fun l y u v rel => endOK l y _ _ (law.add step rel)) (src.2 r)

theorem respects (G : Env n) : Compatible (Ref G) := ⟨refl G nilD,addRef⟩
theorem chainOK {G : Env n} {a : Cost J n} {b : Cost K n} {c : Cost L n}
    {f : Expansion J K} {g : Expansion K L}
    (u : Match (Ref G) a b f) (v : Match (Ref G) b c g) :
    Match (Ref G) a c (chain f g) := by
  intro i op
  refine lift (respects G) v (f op) _ _ ?_ (u _ op)
  intro j ans d e rel pre
  cases ans
  exact trans pre rel

end Research.K80

namespace Research.K80
open K76 OpenBoundary Yuta.K7 Yuta.K1 Yuta.Mixed K77.Linear
variable {I : Type} {J K : Interface I} {i : I} {V : I → Type} {n m : Nat}

-- Necessity against all predicates stable under extending the surrounding use.
def Clients (G : Env n) (a : Cost J n) (b : Cost K n) (f : Expansion J K) :=
  ∀ (V : I → Type) i (p : Comp J V i) (P : ∀ j, V j → Demand n → Prop),
    (∀ j x d e, Ref G d e → P j x d → P j x e) → Every a P p → Every b P (expand f p)

theorem localIff (G : Env n) (a : Cost J n) (b : Cost K n) (f : Expansion J K)
    (live : ∀ i (c : J.Cmd i), Nonempty (J.Reply c)) :
    Match (Ref G) a b f ↔ Clients G a b f := by
  constructor
  · exact fun h _ _ p P closed => lift (respects G) h p P P closed
  · intro all i c
    let idOp : Comp J (Answer J c) i := .ask c (fun r => .ret (.done r))
    let P : ∀ j, Answer J c j → Demand n → Prop :=
      fun _ ans d => match ans with | .done r => Ref G (a c r) d
    have ok : Every a P idOp := by
      refine ⟨live i c,fun r => ?_⟩
      change Ref G (a c r) (plus (a c r) nilD)
      rw [rightId]; exact refl _ _
    have e : expand f idOp = f c := by
      unfold idOp
      rw [expand]
      refine Eq.trans ?_ (rightUnit (f c))
      apply congrArg (K76.bind (f c))
      funext j ans
      cases ans; rfl
    have out := all _ _ idOp P (by
      intro j ans d t rel h
      cases ans; exact trans h rel) ok
    rwa [e] at out

-- The same theorem transports resource certificates along substitution matrices.
-- This is an algebraic transport, not a theorem about arbitrary compiler rescans.
theorem matrix (M : Mat D m n) : Compatible (fun x y => act M x = y) where
  empty := by
    funext i
    simp only [nilD,act,Rig.mc _ (0 : D),Rig.zm,totalZero]
  add := by
    rintro u _ x _ rfl rfl
    exact act_add M u x

theorem transport {G : Env n} {H : Env m} {M : Mat D m n}
    (maps : Yuta.Mixed.Maps G H M) {a : Cost J n} {b : Cost K m} {f : Expansion J K}
    (h : Match (fun x y => act M x = y) a b f)
    (p : Comp J V i) (exit : ∀ j, V j → Demand n)
    (ok : Every a (fun j x d => OK G (plus d (exit j x))) p) :
    Every b (fun j x e => OK H (plus e (act M (exit j x)))) (expand f p) := by
  refine lift (matrix M) h p _ _ ?_ ok
  rintro j x d _ rfl valid
  rw [← (matrix M).add (u := d) (x := exit j x) rfl rfl]
  exact maps _ valid

-- Term substitution and substitution under an output binder commute
-- with expansion for commands independent of the ambient term variables.
theorem mapExpand (f : Expansion J K) (p : Job J n i) (g : Term n → Term m) :
    expand f (mapTerms g p) = mapTerms g (expand f p) := by
  unfold mapTerms
  rw [expandBind]; rfl

theorem spliceExpand (f : Expansion J K) (p : Job J n i) (k : ∀ j, Job J (n+1) j) :
    expand f (splice p k) = splice (expand f p) (fun j => expand f (k j)) := by
  unfold splice
  rw [expandBind]
  simp only [mapExpand]

theorem square (f : Expansion J K) (σ : Sub n m) (p : Job J n i)
    (k : ∀ j, Job J (n+1) j) :
    expand f (mapTerms (sub σ) (splice p k)) =
      splice (mapTerms (sub σ) (expand f p))
        (fun j => mapTerms (sub (under σ)) (expand f (k j))) := by
  rw [mapExpand,spliceExpand,substituteBind]

-- An exit is checked in its real context, with the prefix charged before
-- testing both bounds. Type inference, capture checks and erasure are K7's.
def Exit (fuel : Nat) (Γ : Ctx n) (A t : Term n) (used : Demand n) :=
  let norm : View := fun x => reduce fuel x
  contextOK norm Γ = true ∧ contracts norm t = true ∧ inferWith norm Γ t = some A ∧
    ∃ d plan code, scan norm Γ t = some (d,plan) ∧
      OK (modes Γ) (plus used d) ∧ emit (layout Γ) plan = some code

theorem exitTyped (ok : Exit fuel Γ A t used) : Conv.Typed Γ t A :=
  Conv.sound (fun x => Conv.reduces fuel x) ok.2.2.1

theorem checked (Γ : Ctx n) (fuel : Nat) (A : I → Term n)
    {a : Cost J n} {b : Cost K n} {f : Expansion J K}
    (h : Match (Ref (modes Γ)) a b f) (p : Job J n i)
    (src : Every a (fun j => Exit fuel Γ (A j)) p) :
    Every b (fun j => Exit fuel Γ (A j)) (expand f p) := by
  refine lift (respects _) h p _ _ ?_ src
  rintro j t u v rel ⟨ct,con,ty,d,plan,code,scanOK,budget,emitOK⟩
  exact ⟨ct,con,ty,d,plan,code,scanOK,rel d budget,emitOK⟩
end Research.K80

namespace Research.K80
open K76 OpenBoundary Yuta.K7 Yuta.K1 Yuta.Mixed K77.Linear
variable {I : Type} {J K : Interface I} {i : I} {V S : I → Type} {n : Nat}

-- For each actual successful run, recover one reached leaf, the additive
-- charge on that path, and its unique dynamic exit (not the sum of siblings).
def meter {i : I} (a : Cost J n) (h : Handler J S V E Z) :
    Comp J V i → S i → Option (List E × Z × Demand n)
  | .ret x,s => some ([],h.finish x s,nilD)
  | .ask c k,s => match h.step c s with
    | none => none
    | some ⟨r,e,t⟩ =>
      (meter a h (k r) t).map (fun z => (e::z.1,z.2.1,plus (a c r) z.2.2))

theorem forget (a : Cost J n) (h : Handler J S V E Z) (p : Comp J V i) (s : S i) :
    (meter a h p s).map (fun z => (z.1,z.2.1)) = K76.run h p s := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    simp only [meter,K76.run]
    cases h.step c s with
    | none => rfl
    | some ans =>
      obtain ⟨r,e,t⟩ := ans
      dsimp only
      rw [← ih r t]
      cases meter a h (k r) t <;> rfl

theorem selected (a : Cost J n) (h : Handler J S V E Z) (p : Comp J V i) (s : S i)
    (P : ∀ j, V j → Demand n → Prop) (ok : Every a P p)
    (runOK : meter a h p s = some z) :
    ∃ j x, ∃ t : S j, h.finish x t = z.2.1 ∧ P j x z.2.2 := by
  induction p generalizing P z with
  | ret x => cases runOK; exact ⟨_,x,s,rfl,ok⟩
  | ask c k ih =>
    simp only [meter] at runOK
    cases e : h.step c s with
    | none => simp [e] at runOK
    | some ans =>
      rw [e] at runOK
      obtain ⟨r,ev,t⟩ := ans
      obtain ⟨o,q,rfl⟩ := Option.map_eq_some_iff.mp runOK
      exact ih r t (fun j x d => P j x (plus (a c r) d)) (ok.2 r) q

theorem executed (Γ : Ctx n) (fuel : Nat) (A : I → Term n)
    {a : Cost J n} {b : Cost K n} {f : Expansion J K}
    (h : Match (Ref (modes Γ)) a b f) (p : Job J n i)
    (src : Every a (fun j => Exit fuel Γ (A j)) p)
    (machine : Handler K S (fun _ => Term n) E Z) (s : S i)
    (ok : K76.run machine (expand f p) s = some z) :
    ∃ d j t, ∃ u : S j, meter b machine (expand f p) s = some (z.1,z.2,d) ∧
      machine.finish t u = z.2 ∧ Conv.Typed Γ t (A j) ∧ Exit fuel Γ (A j) t d := by
  rw [← forget b] at ok
  obtain ⟨⟨l,y,d⟩,runOK,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨j,t,u,e,valid⟩ := selected b machine _ s _ (checked Γ fuel A h p src) runOK
  exact ⟨d,j,t,u,runOK,e,exitTyped valid,valid⟩

-- An executable check for a concrete prefix, keeping K7.scan unchanged.
def compileAt (fuel : Nat) (Γ : Ctx n) (t : Term n) (used : Demand n) :
    Option (Term n × Code) := do
  let view : View := fun x => reduce fuel x
  guard (contextOK view Γ && contracts view t)
  let A ← inferWith view Γ t
  let (d,z) ← scan view Γ t
  guard (decide (OK (modes Γ) (plus used d)))
  return (A,← emit (layout Γ) z)

theorem vanilla (fuel : Nat) (Γ : Ctx n) (t : Term n) :
    (compileAt fuel Γ t nilD).map Prod.snd = compile fuel Γ t := by
  let view : View := fun x => reduce fuel x
  unfold compileAt compile check checkWith
  cases a : inferWith view Γ t <;> cases b : scan view Γ t <;>
    simp [view] at a b <;> simp [a,b,leftId,OK,guard] <;>
    split <;> simp_all <;> split <;> try rfl
  rename_i _ ds _ _
  simp only [Option.bind_some]
  cases emit (layout Γ) ds.snd <;> rfl

theorem compileExact (fuel : Nat) (Γ : Ctx n) (A t : Term n) (u : Demand n) :
    Exit fuel Γ A t u ↔ ∃ code, compileAt fuel Γ t u = some (A,code) := by
  let view : View := fun x => reduce fuel x
  cases a : inferWith view Γ t <;> cases b : scan view Γ t <;>
    simp [view] at a b <;> simp [Exit,compileAt,a,b,guard]
  rename_i ty ds
  obtain ⟨d,z⟩ := ds
  cases e : emit (layout Γ) z <;> simp [e] <;>
    split <;> simp [failure] <;> (try split) <;> simp_all <;> grind
end Research.K80

namespace Research.K80
open Yuta.K7 Yuta.K1 Yuta.Mixed
variable {n : Nat}

-- Finite comparison of two prefixes. For live/erased linear channels
-- the exact amount matters; only a forbidden channel matters for reuse.
def Compare (G : Env n) (u v : Demand n) :=
  ∀ i c, (hi (G i)).get c = .many ∨ (u i).get c = (v i).get c

def compareUse (G : Env n) (u v : Demand n) :=
  decide (∀ i c, (hi (G i)).get c = .many ∨ (u i).get c = (v i).get c)

theorem compareSound (h : Compare G u v) : Ref G u v := by
  intro r ok
  have point (i) (c : Fin 2) :
      rank ((lo (G i)).get c) ≤ rank ((plus v r i).get c) ∧
      rank ((plus v r i).get c) ≤ rank ((hi (G i)).get c) := by
    rcases h i c with big|same
    · have low : (lo (G i)).get c = 0 := by
        generalize G i = b at *
        rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases b <;>
          first | rfl | contradiction
      rw [low,big]
      cases (plus v r i).get c <;> decide
    · change _ ≤ rank ((v i).get c + (r i).get c) ∧ rank ((v i).get c + (r i).get c) ≤ _
      rw [← same]
      exact ⟨ok.1 i c,ok.2 i c⟩
  exact ⟨fun i c => (point i c).1,fun i c => (point i c).2⟩

private theorem uniqueUse (l h a b t : Q) (mode : (l = h ∧ (h = 0 ∨ h = 1)) ∨ h = .many)
    (x : rank l ≤ rank (a+t) ∧ rank (a+t) ≤ rank h)
    (y : rank l ≤ rank (b+t) ∧ rank (b+t) ≤ rank h) : h = .many ∨ a = b := by
  rcases mode with ⟨rfl,e|e⟩|e
  · subst l; cases a <;> cases b <;> cases t <;> first | decide | contradiction
  · subst l; cases a <;> cases b <;> cases t <;> first | decide | contradiction
  · exact Or.inl e

theorem compareExact (G : Env n) (u v : Demand n)
    (feasible : ∃ r, OK G (plus u r)) :
    compareUse G u v = true ↔ Ref G u v := by
  unfold compareUse
  rw [decide_eq_true_eq]
  refine ⟨compareSound,?_⟩
  rintro ref i c
  obtain ⟨t,ok⟩ := feasible
  have good := ref t ok
  refine uniqueUse ((lo (G i)).get c) _ _ _ ((t i).get c) ?_
    ⟨ok.1 i c,ok.2 i c⟩ ⟨good.1 i c,good.2 i c⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases G i <;> decide
end Research.K80

namespace Research.K80
open K76 OpenBoundary Yuta.K7 Yuta.K1 Yuta.Mixed K77.Linear
variable {I : Type} {J K : Interface I} {i : I} {V : I → Type} {n m : Nat}

-- Enumeration is an executable specialization. Completeness prevents
-- an issuer from skipping just the refusal branches.
structure Replies (J : Interface I) where
  values : ∀ {i} (c : J.Cmd i), List (J.Reply c)
  complete : ∀ i (c : J.Cmd i) r, r ∈ values c

def audit {i : I} (rs : Replies J) (a : Cost J n)
    (test : ∀ j, V j → Demand n → Bool) : Comp J V i → Bool
  | .ret x => test _ x nilD
  | .ask c k => !(rs.values c).isEmpty && (rs.values c).all fun r =>
    audit rs a (fun j x d => test j x (plus (a c r) d)) (k r)

theorem auditExact (rs : Replies J) (a : Cost J n) (test : ∀ j, V j → Demand n → Bool)
    (p : Comp J V i) :
    audit rs a test p = true ↔ Every a (fun j x d => test j x d = true) p := by
  induction p generalizing test with
  | ret => rfl
  | ask c k ih =>
    simp only [audit,Bool.and_eq_true,List.all_eq_true,ih,Every]
    constructor
    · rintro ⟨h,all⟩
      refine ⟨?_,fun r => all r (rs.complete _ _ r)⟩
      cases eq : rs.values c with
      | nil => simp [eq] at h
      | cons r => exact ⟨r⟩
    · rintro ⟨⟨r⟩,all⟩
      refine ⟨?_,fun r _ => all r⟩
      have h := rs.complete _ c r
      cases eq : rs.values c <;> simp_all

def testExit (fuel : Nat) (Γ : Ctx n) (A t : Term n) (u : Demand n) :=
  match compileAt fuel Γ t u with
  | none => false
  | some (B,_) => decide (B = A)

theorem testExact (fuel : Nat) (Γ : Ctx n) (A t : Term n) (u : Demand n) :
    testExit fuel Γ A t u = true ↔ Exit fuel Γ A t u := by
  rw [compileExact]
  unfold testExit
  cases compileAt fuel Γ t u <;> simp
  rename_i t; cases t; simp

def testOp (rs : Replies K) (G : Env n) (a : Cost J n) (b : Cost K n)
    (f : Expansion J K) (c : J.Cmd i) :=
  audit rs b (fun _ ans d => match ans with
    | .done r => compareUse G (a c r) d) (f c)

theorem opSound (rs : Replies K) (G : Env n) (a : Cost J n) (b : Cost K n)
    (f : Expansion J K) (h : ∀ i (c : J.Cmd i), testOp rs G a b f c = true) :
    Match (Ref G) a b f := by
  intro i c
  have e := h i c
  unfold testOp at e
  rw [auditExact] at e
  refine weaken b _ e ?_
  intro j ans d valid
  cases ans with
  | done r =>
    apply compareSound
    unfold Compare
    exact of_decide_eq_true valid

def testClient (rs : Replies J) (a : Cost J n) (Γ : Ctx n) (fuel : Nat)
    (A : I → Term n) (p : Job J n i) :=
  audit rs a (fun j => testExit fuel Γ (A j)) p

theorem clientExact (rs : Replies J) (a : Cost J n) (Γ : Ctx n) (fuel : Nat)
    (A : I → Term n) (p : Job J n i) :
    testClient rs a Γ fuel A p = true ↔ Every a (fun j => Exit fuel Γ (A j)) p := by
  unfold testClient
  rw [auditExact]
  simp only [testExact]

theorem link (jr : Replies J) (kr : Replies K) (a : Cost J n) (b : Cost K n)
    (f : Expansion J K) (Γ : Ctx n) (fuel : Nat) (A : I → Term n) (p : Job J n i)
    (ops : ∀ i (c : J.Cmd i), testOp kr (modes Γ) a b f c = true)
    (client : testClient jr a Γ fuel A p = true) :
    testClient kr b Γ fuel A (expand f p) = true := by
  rw [clientExact] at client ⊢
  exact checked Γ fuel A (opSound kr _ _ _ _ ops) p client

-- The substituted type is a dependent K7 type. The accompanying budget
-- is a certificate, not a claim that scan of the new syntax equals it.
theorem joint {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m} {M : Mat D m n}
    (typed : Conv.Maps Γ Δ σ) (maps : Yuta.Mixed.Maps (modes Γ) (modes Δ) M)
    {a : Cost J n} {b : Cost K m} {f : Expansion J K}
    (ops : Match (fun x y => act M x = y) a b f)
    (p : Job J n i) (A : I → Term n) (fuel : Nat)
    (ok : Every a (fun j => Exit fuel Γ (A j)) p) :
    Every b (fun j t e => Conv.AtType Δ t (sub σ (A j)) ∧
      ∃ x d plan, t = sub σ x ∧ scan (fun z => reduce fuel z) Γ x = some (d,plan) ∧
      OK (modes Δ) (plus e (act M d))) (expand f (mapTerms (sub σ) p)) := by
  rw [mapExpand,mapTerms,seq]
  refine lift (matrix M) ops p _ _ ?_ ok
  rintro j x d _ rfl exit
  have ty := (exitTyped exit).substitute typed
  obtain ⟨_,_,_,u,plan,_,scanOK,old,_⟩ := exit
  simp only [Every,rightId]
  exact ⟨ty,x,u,plan,rfl,scanOK,by rw [← (matrix M).add (u := d) (x := u) rfl rfl]; exact maps _ old⟩
end Research.K80
