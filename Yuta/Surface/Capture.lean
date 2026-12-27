import Yuta.Surface.Extraction
import Yuta.Surface.Waiting

/-! Transport derivations along agreement of the visible bindings.
Only a successful pattern introduces bindings in an arm. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (Ev)

/-- A possible lookup in the outer environment. The pattern and equation
rules use the names actually supplied to the selected arm. -/
inductive Uses (x : String) : Bool → Syn → Prop where
  | name : Uses x false (.name p x [])
  | head : Uses x false f → Uses x false (.call p f xs)
  | arg : r ∈ xs → Uses x false r → Uses x mode (.call p f xs)
  | lam : x ∉ ps.map Meaning.paramName → Uses x false b → Uses x false (.lam p ps b)
  | lhs : Uses x false l → Uses x true (.same p l r)
  | rhs : Uses x false r → Uses x true (.same p l r)
  | left : z.ty = some l → Uses x mode l → Uses x mode (.tuple p z r)
  | right : Uses x false r → Uses x false (.tuple p z r)
  | product : x ≠ z.name → Uses x true r → Uses x true (.tuple p z r)
  | domain : z.ty = some l → Uses x true l → Uses x true (.arrow p once (z::zs) r)
  | range : x ≠ z.name → Uses x true (.arrow p once zs r) → Uses x true (.arrow p once (z::zs) r)
  | endType : Uses x true r → Uses x true (.arrow p once [] r)
  | annot : Uses x true l → Uses x false (.bind p m pat (some l) u b)
  | value : Uses x false u → Uses x false (.bind p m pat l u b)
  | body : Pattern D Φ pat u a (some B) → B.lookup x = none → Uses x false b →
      Uses x false (.bind p m pat l q b)
  | subject : Uses x false u → Uses x false (.cases p u eq alts)
  | arm : Arm D Φ t a alts B b → Equation D eq eqs → (B ++ eqs).lookup x = none →
      Uses x false b → Uses x false (.cases p u eq alts)
  | proof : Uses x false h → Uses x false (.rewrite p back h b)
  | rewritten : Uses x false b → Uses x false (.rewrite p back h b)

inductive Match : Option (Expr × Expr) → Option (Expr × Expr) → Prop where
  | absent : Match none none
  | hit : Ev t u → Ev a b → Match (some (t,a)) (some (u,b))

variable {D : Language} {Γ Δ B : Context} {Φ : Facts} {x : String}
  {e : Syn} {t a : Expr}

def Matches (Γ Δ : Context) (x : String) := Match (Γ.lookup x) (Δ.lookup x)

def On (Γ Δ : Context) (e : Syn) := ∀ x, Uses x false e → Matches Γ Δ x

def OnType (Γ Δ : Context) (e : Syn) := ∀ x, Uses x true e → Matches Γ Δ x

theorem under (B : Context) (h : B.lookup x = none → Matches Γ Δ x) :
    Matches (B ++ Γ) (B ++ Δ) x := by
  induction B with
  | nil => exact h rfl
  | cons b bs ih =>
    obtain ⟨y,t,a⟩ := b
    unfold Matches
    simp only [List.cons_append,List.lookup_cons] at h ⊢
    cases q : x == y with
    | true => exact .hit (.refl _) (.refl _)
    | false => exact ih (by simpa [q] using h)

theorem underOne {y u b} (h : x ≠ y → Matches Γ Δ x) :
    Matches ((y,u,b)::Γ) ((y,u,b)::Δ) x :=
  under [(y,u,b)] fun no => h (by rintro rfl; simp at no)

theorem On.localName {p ts} (h : On Γ Δ (.name p x ts)) :
    Match (local_ Γ x ts) (local_ Δ x ts) := by
  cases ts with
  | nil => exact h x .name
  | cons => exact .absent

theorem Match.none {v} (m : Match none v) : v = none := by cases m; rfl
theorem Match.some {v u} (m : Match (some u) v) :
    ∃ t a, v = some (t,a) ∧ Ev u.1 t ∧ Ev u.2 a := by
  cases m with | hit l r => exact ⟨_,_,rfl,l,r⟩

theorem On.no {p ts} (h : On Γ Δ (.name p x ts)) (q : local_ Γ x ts = none) :
    local_ Δ x ts = none := by
  have m := h.localName
  rw [q] at m
  exact m.none

theorem Ordinary.move {xs} (o : Ordinary Γ xs e) (h : On Γ Δ e) : Ordinary Δ xs e := by
  cases o with
  | localName q =>
    have m := h.localName
    rw [q] at m
    obtain ⟨_,_,q,_⟩ := m.some
    exact .localName q
  | name q up ne ab inj => exact .name (h.no q) up ne ab inj
  | other no => exact .other no

theorem Constructor.move {xs} (o : Constructor Γ x e xs) (h : On Γ Δ e) :
    Constructor Δ x e xs ∧ ∀ b ∈ xs, On Γ Δ b := by
  cases o with
  | bare q up ne => exact ⟨.bare (h.no q) up ne,fun _ i => by cases i⟩
  | call q up ab inj =>
    refine ⟨.call (On.no (fun x i => h x (.head i)) q) up ab inj,?_⟩
    exact fun _ i k u => h k (.arg i u)

theorem On.fn {p z zs b u X} (h : On Γ Δ (.lam p (z::zs) b)) :
    On ((Meaning.paramName z,u,X)::Γ) ((Meaning.paramName z,u,X)::Δ)
      (Closure.resume p ⟨(Meaning.paramName z,u,X)::Γ,zs,b⟩) := by
  intro k used
  apply underOne
  intro ne
  apply h
  cases zs with
  | nil => exact .lam (by simpa using ne) used
  | cons y ys =>
    change Uses k false (.lam p (y::ys) b) at used
    cases used with
    | lam no i => exact .lam (by rw [List.map_cons,List.mem_cons]; exact not_or.mpr ⟨ne,no⟩) i


theorem Reads.move (r : Reads D Φ Γ e t a) (on : On Γ Δ e) : Reads D Φ Δ e t a := by
  induction r using Reads.rec
    (motive_2 := fun Φ Γ f a xs t b _ => ∀ {Δ}, (∀ e ∈ xs, On Γ Δ e) → Args D Φ Δ f a xs t b)
    (motive_3 := fun Φ Γ xs seen bs ys _ => ∀ {Δ}, (∀ e ∈ xs, On Γ Δ e) → Fields D Φ Δ xs seen bs ys)
    (motive_4 := fun Φ Γ annot a _ => ∀ {Δ}, (∀ e, annot = some e → OnType Γ Δ e) → Annotation D Φ Δ annot a)
    (motive_5 := fun Φ Γ r a _ => ∀ {Δ}, OnType Γ Δ r → Types D Φ Δ r a)
    (motive_6 := fun Φ Γ xs seen bs ys _ => ∀ {Δ}, (∀ e ∈ xs, On Γ Δ e) → Indices D Φ Δ xs seen bs ys)
    generalizing Δ with
  | var q =>
    have m := on.localName
    rw [q] at m
    obtain ⟨_,_,q',l,r⟩ := m.some
    exact .compare (.conv (.var q') (.compute r.symm)) (.equal (.compute l))
  | declared q nm => exact .declared (on.no q) nm
  | refl q mk => exact .refl (on.no q) mk
  | ctor head mk found row len size _ ih =>
    obtain ⟨o,args⟩ := head.move on
    exact .ctor o mk found row len size (ih args)
  | call head _ _ f args =>
    have sub := fun k i => on k (.head i)
    exact .call (head.move sub) (f sub) (args fun _ i k u => on k (.arg i u))
  | unitFn _ ih => exact .unitFn (ih fun k i => on k (.lam (by simp) i))
  | fn _ ih => exact .fn fun u sh j => ih u sh j on.fn
  | pair q _ _ l r => exact .pair q (l fun k i => on k (.left q i)) (r fun k i => on k (.right i))
  | bind _ _ pat _ ann val body =>
    refine .bind (ann ?_) (val fun k i => on k (.value i)) pat
      (body fun k i => under _ fun no => on k (.body pat no i))
    rintro _ rfl k i
    exact on k (.annot i)
  | cases _ pat eq _ sub ih =>
    exact .cases (sub fun k i => on k (.subject i)) pat eq
      (ih fun k i => under _ fun no => on k (.arm pat eq no i))
  | rewrite _ mk _ h b =>
    exact .rewrite (h fun k i => on k (.proof i)) mk (b fun k i => on k (.rewritten i))
  | conv _ q ih => exact .conv (ih on) q
  | compare _ q ih => exact .compare (ih on) q
  | split cover _ ih => exact .split cover fun _ i => ih _ i on
  | impossible no => exact .impossible no
  | nil => exact .nil
  | cons q _ j _ ih more =>
    rename_i h
    exact .cons q (ih (h _ (.head _))) j (more fun _ i => h _ (.tail _ i))
  | noFields => exact .noFields
  | field _ _ ih more =>
    rename_i h
    exact .field (ih (h _ (.head _))) (more fun _ i => h _ (.tail _ i))
  | none => exact .none
  | written _ ih =>
    rename_i h
    exact .written (ih (h _ rfl))
  | reference ref ty => exact .reference ref ty
  | family i _ ih =>
    rename_i h
    exact .family i (ih fun _ a k u => h k (.arg a u))
  | same f _ l _ r il ir =>
    rename_i h
    exact .same f (il fun k i => h k (.lhs i)) l (ir fun k i => h k (.rhs i)) r
  | empty _ ih =>
    rename_i h
    exact .empty (ih fun k i => h k (.endType i))
  | arrow q _ _ ih more =>
    rename_i h
    exact .arrow q (ih fun k i => h k (.domain q i)) fun u sh j =>
      more u sh j fun k i => underOne fun ne => h k (.range ne i)
  | product q _ _ ih more =>
    rename_i h
    exact .product q (ih fun k i => h k (.left q i)) fun u sh j =>
      more u sh j fun k i => underOne fun ne => h k (.product ne i)
  | convert _ q ih =>
    rename_i h
    exact .convert (ih h) q
  | noIndices => exact .noIndices
  | index _ j _ ih more =>
    rename_i h
    exact .index (ih (h _ (.head _))) j (more fun _ i => h _ (.tail _ i))


theorem lookupInputs (θ : SigMap) (Γ : Context) (k : String) :
    (inputs θ Γ).lookup k = (Γ.lookup k).map (fun (u,b) => (θ.act u,θ.act b)) := by
  induction Γ with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨y,u,b⟩ := z
    simp only [inputs,List.map_cons,List.lookup_cons] at ih ⊢
    cases k == y with
    | true => rfl
    | false => exact ih

/-- Agreement may use equations that hold only in this branch. -/
theorem Reads.inBranch (h : Reads D Φ Γ e t a) (agree : TrueAt Φ → On Γ Δ e) :
    Reads D Φ Δ e t a := by
  by_cases ok : TrueAt Φ
  · exact h.move (agree ok)
  · exact .impossible ok

def Covers (ps : List Surface.Param) (b : Syn) :=
  ∀ k, k ∉ ps.map Meaning.paramName → Uses k false b → k ∈ b.refs (ps.map nameOf)

/-- Reuse the derivation of the stored closure at the new capture.
Both environments are instantiated in the same branch. -/
theorem reuse {v : View} {c d : Case} {p ps b g} {w : Reread.Waiting} {θ : SigMap}
    (fits : TrueAt Φ → Reread.Fits θ v c)
    (run : sameWaiting p ps b g w v c = .ok (true,d))
    (covers : Covers ps b)
    (old : Reads D Φ (inputs θ w.view.vars) (.lam p w.params w.body) t (θ.act w.type)) :
    Reads D Φ (inputs θ v.vars) (.lam p ps b) t (θ.act g) := by
  by_cases ok : TrueAt Φ
  · obtain ⟨_,params,body,eq,m⟩ := WaitingProof.sameWaitingAgrees (fits ok) run
      (used := fun k => k ∉ ps.map Meaning.paramName ∧ Uses k false b)
      (fun k i => covers k i.1 i.2)
    rw [params,body] at old
    refine .conv (old.move ?_) (.compute eq)
    intro k i
    cases i with
    | lam no used =>
      have same := m k ⟨no,used⟩
      unfold Matches
      rw [lookupInputs,lookupInputs]
      cases h : v.vars.lookup k <;> cases h' : w.view.vars.lookup k <;>
        rw [h,h'] at same
      · exact .absent
      · contradiction
      · contradiction
      · exact .hit (Agree.symm same.1) (Agree.symm same.2)
  · exact .impossible ok

#print axioms Reads.move
#print axioms reuse

end Surface.Reread.Judgement
