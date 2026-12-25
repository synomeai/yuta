import research.RecursiveGoal
import YutaLang.Rows
import research.GeneratedRows

/-! B3.2d.1–2. A decidable certificate over actual emitted branch code.
The inverse fragment here reverses the fields of each chosen constructor. -/
namespace RecursiveReplay
open YutaRun Direct Direct.Elim Meaning
open GeneratedRows (slots size)
variable {d e : Decl} {ds es : List Decl} {t : Task d ds} {u : Task e es}
variable {P : Value → Prop} {R : Value → Value → Prop}

inductive Fields (P : Value → Prop) (R : Value → Value → Prop) :
    List Field → List Value → List Value → Prop where
  | nil : Fields P R [] [] []
  | pay : P x → live x = true → Fields P R bs xs ys →
      Fields P R (.param::bs) (x::xs) (x::ys)
  | recu : R x y → live x = true → live y = true → Fields P R bs xs ys →
      Fields P R (.child::bs) (x::xs) (y::ys)

variable {bs cs : List Field} {xs ys zs vs : List Value}

theorem Fields.append (f : Fields P R bs xs ys) (g : Fields P R cs zs vs) :
    Fields P R (bs++cs) (xs++zs) (ys++vs) := by
  induction f with
  | nil => exact g
  | pay p l _ ih => exact .pay p l ih
  | recu r x y _ ih => exact .recu r x y ih

theorem Fields.rev (f : Fields P R bs xs ys) :
    Fields P R bs.reverse xs.reverse ys.reverse := by
  induction f with
  | nil => exact .nil
  | pay p l _ ih => simp only [List.reverse_cons]; exact ih.append (.pay p l .nil)
  | recu r x y _ ih => simp only [List.reverse_cons]; exact ih.append (.recu r x y .nil)

theorem Fields.info (f : Fields P R bs xs ys) :
    ys.length = bs.length ∧
    (∀ y, (.param,y) ∈ bs.zip ys → P y ∧ live y = true) ∧
    (∀ y, (.child,y) ∈ bs.zip ys → ∃ x, R x y) := by
  induction f with
  | nil => simp
  | pay p l _ ih => simp_all
  | recu r _ _ _ ih =>
    simp only [List.length_cons, List.zip_cons_cons,List.mem_cons]
    exact ⟨congrArg Nat.succ ih.1,fun y h => ih.2.1 y (by simpa using h),
      fun y h => by rcases h with h|h; cases h; exact ⟨_,r⟩; exact ih.2.2 y h⟩

def Back (r : Table u) (P : Value → Prop) (x y : Value) :=
  Built e P y ∧ Eventually (fun k => run r k y) x

theorem gather {g out : List Value} (r : Table u)
    (len : xs.length = bs.length)
    (pay : ∀ x, (.param,x) ∈ bs.zip xs → P x ∧ live x = true)
    (kids : ∀ x, (.child,x) ∈ bs.zip xs → Built d P x)
    (arr : Arrange .fold (Back r P) (bs.zip xs) g out) :
    (∃ ys, Fields P (Back r P) bs xs ys ∧ Arguments out (slots .fold bs) ys) ∧
    ∀ i, out[size .fold bs + i]? = g[i]? := by
  induction bs generalizing xs g with
  | nil =>
    simp at len; subst xs; cases arr
    exact ⟨⟨_,.nil,.nil⟩,by simp [size]⟩
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [List.zip_cons_cons] at arr
      have next := fun {g' : List Value} (h : Arrange .fold (Back r P) (bs.zip xs) g' out) =>
        ih (Nat.succ.inj len) (fun _ m => pay _ (.tail _ m)) (fun _ m => kids _ (.tail _ m)) h
      rw [slots,size]
      cases arr with
      | pass eq tail =>
        have : b = .param := eq.resolve_left (by decide)
        subst b
        obtain ⟨p,l⟩ := pay x (by simp)
        obtain ⟨⟨_,f,a⟩,idx⟩ := next tail
        refine ⟨⟨_,.pay p l f,.cons (.slot (idx 0) l) l a⟩,fun i => ?_⟩
        rw [GeneratedRows.gap,Nat.add_assoc,idx,Nat.add_comm 1] <;> simp
      | child _ h tail =>
        have l := h.1.liveValue
        obtain ⟨⟨_,f,a⟩,idx⟩ := next tail
        refine ⟨⟨_,.recu h (kids x (by simp)).liveValue l f,.cons (.slot (idx 0) l) l a⟩,fun i => ?_⟩
        rw [GeneratedRows.gap,Nat.add_assoc,idx,Nat.add_comm 2]; rfl

theorem feed (r : Table u) (f : Fields P (Back r P) bs xs ys) (g : List Value) :
    ∃ out, Eventually (fun k => inputs .fold (run r k) (bs.zip ys) g) out ∧
      Arguments out (slots .fold bs) xs ∧ ∀ i, out[size .fold bs + i]? = g[i]? := by
  induction f generalizing g with
  | nil => exact ⟨_,⟨0,fun _ _ => rfl⟩,.nil,by simp [size]⟩
  | @pay x _ _ _ _ l _ ih =>
    obtain ⟨out,h,a,idx⟩ := ih (x::g)
    refine ⟨out,?_,.cons (.slot (idx 0) l) l a,fun i => ?_⟩
    · simpa [inputs,l] using h
    · rw [size,GeneratedRows.gap,Nat.add_assoc,idx,Nat.add_comm 1] <;> simp
  | @recu x y _ _ _ h l m _ ih =>
    obtain ⟨out,⟨n,v⟩,a,idx⟩ := ih (x::.absent::g)
    obtain ⟨k,hk⟩ := h.2
    refine ⟨out,⟨n+k,fun i hi => ?_⟩,.cons (.slot (idx 0) l) l a,fun i => ?_⟩
    · have eq : run r i y = .ok x := hk i (by omega)
      simpa [inputs,m,eq,bind,Except.bind] using v i (by omega)
    · rw [size,GeneratedRows.gap,Nat.add_assoc,idx,Nat.add_comm 2]; rfl

theorem revArgs {g codes} (h : Arguments g codes xs) :
    Arguments g codes.reverse xs.reverse := by
  suffices ∀ cs vs, Arguments g cs vs → Arguments g (codes.reverse ++ cs) (xs.reverse ++ vs) by
    simpa using this [] [] .nil
  induction h with
  | nil => exact fun _ _ p => p
  | cons a l _ ih =>
    intro cs vs p
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ _ (.cons a l p)

def expectedCode (bs : List Field) (i : Nat) :=
  (slots .fold bs).reverse.foldl Code.app (.app (.slot (size .fold bs + i)) .absent)

def MatchRow (w : Table t) (r : Table u) (j : Tag d) (i : Tag e) (a b : Nat) :=
  row e i = (row d j).reverse ∧
  (frame (d::ds))[a]? = some (maker e i) ∧
  (frame (e::es))[b]? = some (maker d j) ∧
  (w j).code = expectedCode (row d j) a ∧
  (r i).code = expectedCode (row e i) b

def Check (w : Table t) (r : Table u) :=
  t.kind = .fold ∧ u.kind = .fold ∧
  ∀ j, ∃ i, ∃ a : Fin (width (d::ds)), ∃ b : Fin (width (e::es)), MatchRow w r j i a b

local instance (v : Option Value) (i : Tag d) : Decidable (v = some (maker d i)) := by
  unfold maker
  match v with
  | some (.closure false c []) =>
    exact decidable_of_iff (c = lams (row d i).length (.lam true (selector d i))) (by simp)
  | none | some .absent | some (.atom ..) | some (.pair ..) |
    some (.closure true ..) | some (.closure false _ (_::_)) => exact isFalse (by intro h; cases h)

instance (w : Table t) (r : Table u) : Decidable (Check w r) := by
  unfold Check MatchRow
  infer_instance

theorem localProof {w : Table t} {r : Table u} (h : Check w r) (P : Value → Prop) :
    LocalLaw w P (Back r P) := by
  intro j xs g built arr
  obtain ⟨i,a,b,rows,fw,fr,cw,cr⟩ := h.2.2 j
  rw [h.1] at arr
  generalize eq : node d j xs = x at built
  cases built with
  | make j' xs' len pay kids =>
    obtain ⟨rfl,rfl⟩ := injective eq
    obtain ⟨⟨ys,f,args⟩,idx⟩ := gather r len pay kids arr
    have flipped := f.rev
    rw [← rows] at flipped
    obtain ⟨arity,p,k⟩ := flipped.info
    refine ⟨node e i ys.reverse,?_,.make i _ arity p ?_,?_⟩
    · rw [cw]
      exact construct (f := .slot (size .fold (row d j) + a.val))
        (.slot ((idx a.val).trans fw) rfl) (revArgs args) arity
    · intro y hy
      obtain ⟨_,v⟩ := k y hy
      exact v.1
    · obtain ⟨out,⟨n,ev⟩,back,idx'⟩ := feed r flipped (frame (e::es))
      have rev := revArgs back
      rw [List.reverse_reverse] at rev
      have rr : Runs out (r i).code (node d j xs) := by
        rw [cr]
        exact construct (f := .slot (size .fold (row e i) + b.val))
          (.slot ((idx' b.val).trans fr) rfl) rev len
      obtain ⟨m,done⟩ := rr.eventually
      refine ⟨n+m+1,fun fuel le => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
        dsimp only at ev ⊢
        rw [equation r fuel i _ arity,h.2.1,ev fuel (by omega)]
        exact done _ (by omega)

open YutaLang.Rows

def CertifiedPair (w r : Checked) :=
  ∀ (P : Value → Prop) (x : Value), Built w.layout.root.decl P x →
    Eventually (fun k => (run w.table k x).bind (run r.table k)) x

private def checkTables (f : File) : E (Σ w : Checked, Σ r : Checked, PLift (CertifiedPair w r)) := do
  let [a,b,_] := f.signatures | throw "expected signatures"
  let [p,q,_] := f.definitions | throw "expected definitions"
  let r ← compileFile 256 {f with signatures := [a], definitions := [p]}
  let w ← compileFile 256 {f with signatures := [b], definitions := [q]}
  if h : Check w.table r.table then
    return ⟨w,r,⟨fun P _ hx => RecursiveGoal.vmRoundTrip w.table r.table (localProof h P) hx⟩⟩
  throw "no reverse-layout proof"

def certify (f : File) : E (Σ w : Checked, Σ r : Checked, PLift (CertifiedPair w r)) := do
  let _ ← RecursiveGoal.replay f
  checkTables f

-- Check the saved programs too. Reject the well-typed wrong permutation
-- even if the earlier source-level correspondence check is bypassed.
#guard ((parseRows (include_str "../Examples/B32/Recursive/Sequence.yuta")).bind certify).isOk
#guard ((parseRows (include_str "../Examples/B32/Recursive/Documents.yuta")).bind certify).isOk
#guard !((RecursiveGoal.wrong false).bind checkTables).isOk
#guard !((RecursiveGoal.wrong true).bind certify).isOk
-- Identity is a valid inverse of itself, outside the reversal VM lemma.
def identityReader := RecursiveGoal.tree.replace "Join(right, mark, left)" "Join(left, mark, right)"
#guard (RecursiveGoal.derive identityReader).isOk
#guard !((RecursiveGoal.derive identityReader).bind certify).isOk

#guard ((RecursiveGoal.derive RecursiveGoal.reader).bind certify).isOk
#guard ((RecursiveGoal.derive RecursiveGoal.tree).bind certify).isOk
#guard ((RecursiveGoal.derive RecursiveGoal.aliases).bind certify).isOk
#guard !((RecursiveGoal.wrong false).bind certify).isOk

end RecursiveReplay
