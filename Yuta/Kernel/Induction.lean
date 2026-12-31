import Yuta.Kernel.Typing

/-! Restricted induction principles derived from Derivation.rec.
Use ordinary induction on Derivation for properties spanning both
judgments. For a fixed signature or family table these two specializations
omit the unrelated goals and retain the list and branch hypotheses. -/

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Yuta.Admission YutaUsage

/-- Restrict induction to one signature and its typing premises. -/
theorem Types.induct {d : Sig}
    {motive_1 : ∀ g t a, Types d g t a → Prop}
    {motive_2 : ∀ g seen bs xs, Insts d g seen bs xs → Prop}
    {motive_3 : ∀ g n ps k xs m cs, Arms d g n ps k xs m cs → Prop}
    (var : ∀ {g : Ctx} {i b} (a : g[i]? = some b), motive_1 g (.var i) (lift (i + 1) b.ty) (Derivation.var a))
    (global : ∀ {key c g} (a : d.hole? key = some c), motive_1 g (.global key) c.binding.ty (Derivation.global
      a))
    (univ : ∀ {g l}, motive_1 g (.univ l) (.univ (l + 1)) Derivation.univ)
    (pi : ∀ {g a l b e r k} (a_1 : Types d g a (.univ l)) (a_2 : Types d (⟨b,a⟩ :: g) e (.univ r)), motive_1 _
      _ _ a_1 → motive_1 _ _ _ a_2 → motive_1 g (.pi k b a e) (.univ (max l r)) (Derivation.pi a_1 a_2))
    (sigma : ∀ {g a l b e r c} (a_1 : Types d g a (.univ l)) (a_2 : Types d (⟨b,a⟩ :: g) e (.univ r)),
      motive_1 _ _ _ a_1 → motive_1 _ _ _ a_2 → motive_1 g (.sigma b c a e) (.univ (max l r))
      (Derivation.sigma a_1 a_2))
    (lam : ∀ {g a l b e u k} (a_1 : Types d g a (.univ l)) (a_2 : Types d (⟨b,a⟩ :: g) e u), motive_1 _ _ _
      a_1 → motive_1 _ _ _ a_2 → motive_1 g (.lam k b a e) (.pi k b a u) (Derivation.lam a_1 a_2))
    (app : ∀ {g f ty k b a e x} (a_1 : Types d g f ty) (a_2 : Join ty (.pi k b a e)) (a_3 : Insts d g []
      [⟨b,a⟩] [x]), motive_1 _ _ _ a_1 → motive_2 _ _ _ _ a_3 → motive_1 g (f.app x) (Yuta.Term.subst [x] e)
      (Derivation.app a_1 a_2 a_3))
    (pack : ∀ {g s l b c a e x y} (a_1 : Types d g s (.univ l)) (a_2 : Join s (.sigma b c a e)) (a_3 : Insts d
      g [] [⟨b,a⟩, ⟨c,e⟩] [x, y]), motive_1 _ _ _ a_1 → motive_2 _ _ _ _ a_3 → motive_1 g (s.pack x y) s
      (Derivation.pack a_1 a_2 a_3))
    (split : ∀ {g x ty b c a u m l e} (a_1 : Types d g x ty) (a_2 : Join ty (.sigma b c a u)) (a_3 : Types d
      (Binder.index ty :: g) m (.univ l)) (a_4 : Types d (⟨c,u⟩ :: ⟨b,a⟩ :: g) e (exposePair ty m)), motive_1
      _ _ _ a_1 → motive_1 _ _ _ a_3 → motive_1 _ _ _ a_4 → motive_1 g (x.split m e) (Yuta.Term.subst [x] m)
      (Derivation.split a_1 a_2 a_3 a_4))
    (fam : ∀ {key f g xs} (a : d.find key = some f) (a_1 : Insts d g [] (List.map Binder.index
      f.shape.indices) xs), motive_2 _ _ _ _ a_1 → motive_1 g (.fam key xs) (.univ 0) (Derivation.fam a a_1))
    (intro : ∀ {key f j row g xs} (a : d.find key = some f) (a_1 : f.shape.rows[j]? = some row) (a_2 : Insts d
      g [] (List.map (Field.binding key) row.fields) xs), motive_2 _ _ _ _ a_2 → motive_1 g (.intro key j xs)
      (.fam key (List.map (Yuta.Term.subst xs.reverse) row.result)) (Derivation.intro a a_1 a_2))
    (elim : ∀ {key f g x ty ix m l routes bs} (a : d.find key = some f) (a_1 : routes.length =
      f.shape.rows.length) (a_2 : bs.length = f.shape.rows.length) (a_3 : Types d g x ty) (a_4 : Join ty (.fam
      key ix)) (a_5 : (List.take f.params ix).length = f.params) (a_6 : Idle f.params m) (a_7 : Types d g m
      (given Calls.many [] (List.take f.params f.shape.indices) (List.take f.params ix) (Yuta.Term.subst (List.take
      f.params ix).reverse (Yuta.Typing.motiveTy key f l)))) (a_8 : Arms d g f.params (List.take f.params
      f.shape.indices) key (List.take f.params ix) m (f.shape.rows.zipIdx.zip (routes.zip bs))), motive_1 _ _
      _ a_3 → motive_1 _ _ _ a_7 → motive_3 _ _ _ _ _ _ _ a_8 → motive_1 g (.elim key routes m bs x) (apps m
      (ix ++ [x])) (Derivation.elim a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8))
    (conv : ∀ {g t a b} (a_1 : Types d g t a) (a_2 : Join a b), motive_1 _ _ _ a_1 → motive_1 g t b
      (Derivation.conv a_1 a_2))
    (nil : ∀ {g seen}, motive_2 g seen [] [] Derivation.nil)
    (cons : ∀ {g x seen bs xs b} (a : Types d g x (Yuta.Term.subst seen b.ty)) (a_1 : Insts d g (x :: seen) bs xs),
      motive_1 _ _ _ a → motive_2 _ _ _ _ a_1 → motive_2 g seen (b :: bs) (x :: xs) (Derivation.cons a a_1))
    (empty : ∀ {g n Ps key ps m}, motive_3 g n Ps key ps m [] Derivation.empty)
    (branch : ∀ {n key ps row bits m s arm g Ps j rest} (a : branchScope n key ps row bits m = Except.ok s)
      (a_1 : Idle n arm) (a_2 : Types d g arm (given Calls.once [] Ps ps (s.expected key j row m))) (a_3 :
      Arms d g n Ps key ps m rest), motive_1 _ _ _ a_2 → motive_3 _ _ _ _ _ _ _ a_3 → motive_3 g n Ps key ps m
      (((row, j), bits, arm) :: rest) (Derivation.branch a a_1 a_2 a_3))
    {g t a} (p : Types d g t a) : motive_1 g t a p := by
  let P : ∀ x, Derivation x → Prop
    | .tyAt c s' g x a, q => ∀ e : c = true, ∀ h : s' = d, motive_1 g x a (by subst c; subst s'; exact q)
    | .args s' g seen bs xs, q => ∀ h : s' = d, motive_2 g seen bs xs (h ▸ q)
    | .arms s' g n Ps k ps m cs, q => ∀ h : s' = d, motive_3 g n Ps k ps m cs (h ▸ q)
    | _, _ => True
  suffices h : ∀ x (q : Derivation x), P x q from h _ p rfl rfl
  intro x q
  induction q with
  | var h0 => rintro rfl rfl; exact var h0
  | global h0 => rintro rfl rfl; exact global h0
  | univ => rintro rfl rfl; exact univ
  | pi h0 h1 ih0 ih1 => rintro rfl rfl; exact pi h0 h1 (ih0 rfl rfl) (ih1 rfl rfl)
  | sigma h0 h1 ih0 ih1 => rintro rfl rfl; exact sigma h0 h1 (ih0 rfl rfl) (ih1 rfl rfl)
  | lam h0 h1 ih0 ih1 => rintro rfl rfl; exact lam h0 h1 (ih0 rfl rfl) (ih1 rfl rfl)
  | app h0 h1 h2 ih0 ih1 => rintro rfl rfl; exact app h0 h1 h2 (ih0 rfl rfl) (ih1 rfl)
  | pack h0 h1 h2 ih0 ih1 => rintro rfl rfl; exact pack h0 h1 h2 (ih0 rfl rfl) (ih1 rfl)
  | split h0 h1 h2 h3 ih0 ih1 ih2 => rintro rfl rfl; exact split h0 h1 h2 h3 (ih0 rfl rfl) (ih1 rfl rfl) (ih2 rfl rfl)
  | fam h0 h1 ih0 => rintro rfl rfl; exact fam h0 h1 (ih0 rfl)
  | intro h0 h1 h2 ih0 => rintro rfl rfl; exact intro h0 h1 h2 (ih0 rfl)
  | elim h0 h1 h2 h3 h4 h5 h6 h7 h8 ih0 ih1 ih2 => rintro rfl rfl; exact elim h0 h1 h2 h3 h4 h5 h6 h7 h8 (ih0 rfl rfl) (ih1 rfl rfl) (ih2 rfl)
  | conv h0 h1 ih0 => intro _; rintro rfl; exact conv h0 h1 (ih0 rfl rfl)
  | nil => rintro rfl; exact nil
  | cons h0 h1 ih0 ih1 => rintro rfl; exact cons h0 h1 (ih0 rfl rfl) (ih1 rfl)
  | empty => rintro rfl; exact empty
  | branch h0 h1 h2 h3 ih0 ih1 => rintro rfl; exact branch h0 h1 h2 h3 (ih0 rfl rfl) (ih1 rfl)
  | _ => trivial

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Yuta.Typing YutaUsage

/-- Restrict induction to written terms. Placed typing premises remain
available as evidence, with no requirement to prove a property of them. -/
theorem Admit.induct {D : Fams}
    {motive_1 : ∀ s live t u, Admit D s live t u → Prop}
    {motive_2 : ∀ s live ms xs u, Hands D s live ms xs u → Prop}
    {motive_3 : ∀ s live n k cs ps, Branches D s live n k cs ps → Prop}
    (var : ∀ {i} {S : Scope} {live} (a : i < S.names.length), motive_1 S live (.var i) (delta i) (Yuta.Typing.Derivation.useVar
      a))
    (univ : ∀ {S : Scope} {live l}, motive_1 S live (.univ l) zero Yuta.Typing.Derivation.useUniv)
    (pi : ∀ {b} {S : Scope} {a u e v live k} (a_1 : Asks D.sig S.ctx ⟨b,S.at_ a⟩) (a_2 : Admit D S false a u)
      (a_3 : Admit D (S.bind ⟨b,S.at_ a⟩) false e v), motive_1 _ _ _ _ a_2 → motive_1 _ _ _ _ a_3 → motive_1 S
      live (.pi k b a e) zero (Yuta.Typing.Derivation.usePi a_1 a_2 a_3))
    (sigma : ∀ {b c} {S : Scope} {a u e v live} (a_1 : Asks D.sig S.ctx ⟨b,S.at_ a⟩) (a_2 : Asks D.sig
      (⟨b,S.at_ a⟩ :: S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩) (a_3 : Admit D S false a u) (a_4 : Admit D
      (S.bind ⟨b,S.at_ a⟩) false e v), motive_1 _ _ _ _ a_3 → motive_1 _ _ _ _ a_4 → motive_1 S live (.sigma b
      c a e) zero (Yuta.Typing.Derivation.useSigma a_1 a_2 a_3 a_4))
    (lam : ∀ {b} {S : Scope} {a u live e v k} (a_1 : Asks D.sig S.ctx ⟨b,S.at_ a⟩) (a_2 : Admit D S false a u)
      (a_3 : Admit D (S.bind ⟨b,S.at_ a⟩) live e v) (a_4 : Demand.closure live S k b v), motive_1 _ _ _ _ a_2 → motive_1 _ _ _ _ a_3 → motive_1 S live (.lam k b a e)
      (tail v) (Yuta.Typing.Derivation.useLam a_1 a_2 a_3 a_4))
    (redex : ∀ {b} {S : Scope} {a w live x v e u k} (a_1 : Asks D.sig S.ctx ⟨b,S.at_ a⟩) (a_2 : TypeOf D.sig
      S.ctx (S.at_ a)) (a_3 : Types D.sig S.ctx (S.at_ x) (S.at_ a)) (a_4 : Gives D.sig S.ctx b (S.at_ x))
      (a_5 : Admit D S false a w) (a_6 : Admit D S (Demand.input live b) x v) (a_7 : Admit D (S.put b (S.at_
      x)) live e u) (a_8 : Demand.substitution live b u), motive_1 _ _ _ _ a_5 → motive_1 _ _ _ _ a_6 → motive_1
      _ _ _ _ a_7 → motive_1 S live (.app (.lam k b a e) x) (plus (times b.weight v) (tail u)) (Admit.redex a_1
      a_2 a_3 a_4 a_5 a_6 a_7 a_8))
    (app : ∀ {f k b a e} {S : Scope} {live u x v} (a_1 : IsLambda f = false) (a_2 : Types D.sig S.ctx (S.at_
      f) (.pi k b a e)) (a_3 : Admit D S live f u) (a_4 : Admit D S (Demand.input live b) x v) (a_5 : Gives
      D.sig S.ctx b (S.at_ x)), motive_1 _ _ _ _ a_3 → motive_1 _ _ _ _ a_4 → motive_1 S live (f.app x) (plus
      u (times b.weight v)) (Yuta.Typing.Derivation.useApp a_1 a_2 a_3 a_4 a_5))
    (pack : ∀ {b c l r} {S : Scope} {a w live x u y v} (a_1 : Join (S.at_ a) (.sigma b c l r)) (a_2 : Admit D
      S false a w) (a_3 : Admit D S (Demand.input live b) x u) (a_4 : Admit D S (Demand.input live c) y v) (a_5
      : Gives D.sig S.ctx b (S.at_ x)) (a_6 : Gives D.sig S.ctx c (S.at_ y)), motive_1 _ _ _ _ a_2 → motive_1
      _ _ _ _ a_3 → motive_1 _ _ _ _ a_4 → motive_1 S live (a.pack x y) (plus (times b.weight u) (times
      c.weight v)) (Yuta.Typing.Derivation.usePack a_1 a_2 a_3 a_4 a_5 a_6))
    (split : ∀ {b c a e} {S : Scope} {live x u m w t v} (a_1 : Types D.sig S.ctx (S.at_ x) (.sigma b c a e))
      (a_2 : TypeOf D.sig S.ctx (.sigma b c a e)) (a_3 : Admit D S live x u) (a_4 : Admit D (S.bind
      (Binder.index (.sigma b c a e))) false m w) (a_5 : Admit D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v) (a_6 :
      Demand.fields live b c v), motive_1 _ _ _ _ a_3 → motive_1 _ _ _ _ a_4 → motive_1 _ _ _
      _ a_5 → motive_1 S live (x.split m t) (plus u (tail (tail v))) (Admit.split a_1 a_2 a_3 a_4 a_5 a_6))
    (fam : ∀ {key f} {S : Scope} {xs u live} (a : D.sig.find key = some f) (a_1 : Hands D S false (List.map
      (fun _ => Mode.index) f.shape.indices) xs u) (a_2 : Filled D.sig S.ctx (D.need key) (List.map S.at_
      xs)), motive_2 _ _ _ _ _ a_1 → motive_1 S live (.fam key xs) zero (Yuta.Typing.Derivation.useFam a a_1 a_2))
    (intro : ∀ {key f j row} {S : Scope} {live xs u} (a : D.sig.find key = some f) (a_1 : f.shape.rows[j]? =
      some row) (a_2 : Hands D S live (List.map Binder.mode (List.map (Field.binding key) row.fields)) xs u)
      (a_3 : Filled D.sig S.ctx (D.need key) (List.map S.at_ xs)), motive_2 _ _ _ _ _ a_2 → motive_1 S live
      (.intro key j xs) u (Yuta.Typing.Derivation.useIntro a a_1 a_2 a_3))
    (elim : ∀ {key f} {S : Scope} {m w live x u ps p bs} (a : D.sig.find key = some f) (a_1 : p.length =
      f.shape.rows.length) (a_2 : bs.length = f.shape.rows.length) (a_3 : Admit D S false m w) (a_4 : Admit D
      S live x u) (a_5 : Branches D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps), motive_1 _ _
      _ _ a_3 → motive_1 _ _ _ _ a_4 → motive_3 _ _ _ _ _ _ a_5 → motive_1 S live (.elim key p m bs x) (plus u
      (spent ps)) (Yuta.Typing.Derivation.useElim a a_1 a_2 a_3 a_4 a_5))
    (nil : ∀ {S : Scope} {live}, motive_2 S live [] [] zero Yuta.Typing.Derivation.useNil)
    (cons : ∀ {S : Scope} {live x u b bs xs v} (a : Admit D S (Demand.input live b) x u) (a_1 : Gives D.sig
      S.ctx b (S.at_ x)) (a_2 : Hands D S live bs xs v), motive_1 _ _ _ _ a → motive_2 _ _ _ _ _ a_2 →
      motive_2 S live (b :: bs) (x :: xs) (plus (times b.weight u) v) (Yuta.Typing.Derivation.useCons a a_1 a_2))
    (empty : ∀ {S : Scope} {live n key}, motive_3 S live n key [] [] Yuta.Typing.Derivation.useEmpty)
    (branch : ∀ {n key qs row bits m b} {S : Scope} {live arm u rest ps j} (a : branchScope n key qs row bits
      m = Except.ok b) (a_1 : Admit D S live arm u) (a_2 : Branches D S live n key rest ps), motive_1 _ _ _ _
      a_1 → motive_3 _ _ _ _ _ _ a_2 → motive_3 S live n key (((row, j), bits, arm) :: rest) ((b.recursive, u)
      :: ps) (Yuta.Typing.Derivation.useBranch a a_1 a_2))
    {s l t u} (p : Admit D s l t u) : motive_1 s l t u p := by
  let P : ∀ x, Derivation x → Prop
    | .use s' s l t u, q => ∀ h : s' = D, motive_1 s l t u (h ▸ q)
    | .pass s' s l ms xs u, q => ∀ h : s' = D, motive_2 s l ms xs u (h ▸ q)
    | .bills s' s l n k cs ps, q => ∀ h : s' = D, motive_3 s l n k cs ps (h ▸ q)
    | _, _ => True
  suffices h : ∀ x (q : Derivation x), P x q from h _ p rfl
  intro x q
  induction q with
  | useVar h0 => rintro rfl; exact var h0
  | useUniv => rintro rfl; exact univ
  | usePi h0 h1 h2 ih0 ih1 => rintro rfl; exact pi h0 h1 h2 (ih0 rfl) (ih1 rfl)
  | useSigma h0 h1 h2 h3 ih0 ih1 => rintro rfl; exact sigma h0 h1 h2 h3 (ih0 rfl) (ih1 rfl)
  | useLam h0 h1 h2 h3 ih0 ih1 => rintro rfl; exact lam h0 h1 h2 h3 (ih0 rfl) (ih1 rfl)
  | useRedex h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih0 ih1 ih2 => rintro rfl; exact redex h0 ⟨_,h1⟩ h2 h3 h4 h5 h6 h7 (ih0 rfl) (ih1 rfl) (ih2 rfl)
  | useApp h0 h1 h2 h3 h4 _ ih0 ih1 => rintro rfl; exact app h0 h1 h2 h3 h4 (ih0 rfl) (ih1 rfl)
  | usePack h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 => rintro rfl; exact pack h0 h1 h2 h3 h4 h5 (ih0 rfl) (ih1 rfl) (ih2 rfl)
  | useSplit h0 h1 h2 h3 h4 h5 _ _ ih0 ih1 ih2 => rintro rfl; exact split h0 ⟨_,h1⟩ h2 h3 h4 h5 (ih0 rfl) (ih1 rfl) (ih2 rfl)
  | useFam h0 h1 h2 ih0 => rintro rfl; exact fam h0 h1 h2 (ih0 rfl)
  | useIntro h0 h1 h2 h3 ih0 => rintro rfl; exact intro h0 h1 h2 h3 (ih0 rfl)
  | useElim h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 => rintro rfl; exact elim h0 h1 h2 h3 h4 h5 (ih0 rfl) (ih1 rfl) (ih2 rfl)
  | useNil => rintro rfl; exact nil
  | useCons h0 h1 h2 ih0 ih1 => rintro rfl; exact cons h0 h1 h2 (ih0 rfl) (ih1 rfl)
  | useEmpty => rintro rfl; exact empty
  | useBranch h0 h1 h2 ih0 ih1 => rintro rfl; exact branch h0 h1 h2 (ih0 rfl) (ih1 rfl)
  | _ => trivial

end Yuta.Admission
