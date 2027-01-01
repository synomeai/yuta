import Yuta.Kernel_Typing

/-! Restricted induction principles derived from Derivation.rec.
The constructor applications infer the premise types and result indices.
Only recursive premises receive induction hypotheses.
Use ordinary induction on Derivation for properties spanning both
judgments. For a fixed signature or family table these two specializations
omit the unrelated goals and retain the list and branch hypotheses. -/

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Yuta.Admission YutaUsage

-- Inversion on the two lists of premises is independent of name resolution.
theorem instLength {R : Resolution} {d : Sig} {g seen bs xs} (ok : InstsWith R d g seen bs xs) : xs.length = bs.length := by
  induction bs generalizing seen xs with
  | nil => cases ok; rfl
  | cons b bs ih => cases ok with | cons _ tail => exact congrArg Nat.succ (ih tail)

/-- A prefix and its continuation can be checked separately. The suffix
receives exactly the substitution produced by the prefix. -/
theorem InstsWith.append_iff {R : Resolution} {d : Sig} {g seen bs xs cs ys}
    (len : xs.length = bs.length) :
    InstsWith R d g seen (bs ++ cs) (xs ++ ys) ↔
      InstsWith R d g seen bs xs ∧ InstsWith R d g (xs.reverse ++ seen) cs ys := by
  induction bs generalizing seen xs with
  | nil =>
    cases List.length_eq_zero_iff.mp len
    exact ⟨fun h => ⟨.nil,h⟩,And.right⟩
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.reverse_cons,List.append_assoc,List.cons_append]
      constructor
      · rintro h
        cases h with
        | cons j tail =>
          obtain ⟨a,c⟩ := (ih (Nat.succ.inj len)).mp tail
          exact ⟨.cons j a,c⟩
      · rintro ⟨h,c⟩
        cases h with
        | cons j a => exact .cons j ((ih (Nat.succ.inj len)).mpr ⟨a,c⟩)

theorem InstsWith.append {R : Resolution} {d : Sig} {g seen bs xs cs ys}
    (a : InstsWith R d g seen bs xs) (b : InstsWith R d g (xs.reverse ++ seen) cs ys) :
    InstsWith R d g seen (bs ++ cs) (xs ++ ys) :=
  (append_iff (instLength a)).mpr ⟨a,b⟩

theorem InstsWith.split {R : Resolution} {d : Sig} {g seen bs cs xs}
    (h : InstsWith R d g seen (bs ++ cs) xs) :
    InstsWith R d g seen bs (xs.take bs.length) ∧
      InstsWith R d g ((xs.take bs.length).reverse ++ seen) cs (xs.drop bs.length) := by
  apply (append_iff (by rw [List.length_take,instLength h,List.length_append]; omega)).mp
  rwa [List.take_append_drop]

theorem selected {R : Resolution} {d : Sig} {g : Ctx} {n Ps key ps m} {cs : Cases}
    (ok : ArmsWith R d g n Ps key ps m cs) {row j bits arm} (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope n key ps row bits m = .ok s ∧ TypesWith R d g arm (given .once [] Ps ps (s.expected key j row m)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch scope _ term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact ⟨_,scope,term⟩
      · exact ih rest tail

/-- Restrict induction to one signature and its typing premises. -/
theorem Types.induct {resolve : Resolution} {d : Sig}
    {motive_1 : ∀ g t a, TypesWith resolve d g t a → Prop}
    {motive_2 : ∀ g seen bs xs, InstsWith resolve d g seen bs xs → Prop}
    {motive_3 : ∀ g n ps k xs m cs, ArmsWith resolve d g n ps k xs m cs → Prop}
    (var : ∀ {g i b} lookup, motive_1 _ _ _ (@Derivation.var resolve g i b true d lookup))
    (global : ∀ {key c g} found, motive_1 _ _ _ (@Derivation.global resolve key c true g d found))
    (univ : ∀ {g l}, motive_1 _ _ _ (@Derivation.univ resolve true g l d))
    (pi : ∀ {g a l b e r k} dom body,
      motive_1 _ _ _ dom → motive_1 _ _ _ body →
      motive_1 _ _ _ (@Derivation.pi resolve g a l b e r true k d dom body))
    (sigma : ∀ {g a l b e r c} fst snd,
      motive_1 _ _ _ fst → motive_1 _ _ _ snd →
      motive_1 _ _ _ (@Derivation.sigma resolve g a l b e r true c d fst snd))
    (lam : ∀ {g a l b e u k} dom body,
      motive_1 _ _ _ dom → motive_1 _ _ _ body →
      motive_1 _ _ _ (@Derivation.lam resolve g a l b e u true k d dom body))
    (app : ∀ {g f ty k b a e x} fn head arg,
      motive_1 _ _ _ fn → motive_2 _ _ _ _ arg →
      motive_1 _ _ _ (@Derivation.app resolve g f ty k b a e x true d fn head arg))
    (pack : ∀ {g s l b c a e x y} ann head fields,
      motive_1 _ _ _ ann → motive_2 _ _ _ _ fields →
      motive_1 _ _ _ (@Derivation.pack resolve g s l b c a e x y true d ann head fields))
    (split : ∀ {g x ty b c a u m l e} subj head mot body,
      motive_1 _ _ _ subj → motive_1 _ _ _ mot → motive_1 _ _ _ body →
      motive_1 _ _ _ (@Derivation.split resolve g x ty b c a u m l e true d subj head mot body))
    (fam : ∀ {key f g xs} found indices,
      motive_2 _ _ _ _ indices → motive_1 _ _ _ (@Derivation.fam resolve key f g xs true d found indices))
    (intro : ∀ {key f j row g xs} found tag fields,
      motive_2 _ _ _ _ fields →
      motive_1 _ _ _ (@Derivation.intro resolve key f j row g xs true d found tag fields))
    (elim : ∀ {key f g x ty ix m l routes bs} found paths count subj head len idle mot arms,
      motive_1 _ _ _ subj → motive_1 _ _ _ mot → motive_3 _ _ _ _ _ _ _ arms →
      motive_1 _ _ _ (@Derivation.elim resolve key f g x ty ix m l true routes bs d found paths count subj head len idle mot arms))
    (conv : ∀ {g t a b} term eq,
      motive_1 _ _ _ term → motive_1 _ _ _ (@Derivation.conv resolve g t a b d term eq))
    (nil : ∀ {g seen}, motive_2 _ _ _ _ (@Derivation.nil resolve g seen d))
    (cons : ∀ {g x seen bs xs b} first rest,
      motive_1 _ _ _ first → motive_2 _ _ _ _ rest →
      motive_2 _ _ _ _ (@Derivation.cons resolve g x seen bs xs b d first rest))
    (empty : ∀ {g n Ps key ps m}, motive_3 _ _ _ _ _ _ _ (@Derivation.empty resolve g n Ps key ps m d))
    (branch : ∀ {n key ps row bits m s arm g Ps j rest} scope idle body next,
      motive_1 _ _ _ body → motive_3 _ _ _ _ _ _ _ next →
      motive_3 _ _ _ _ _ _ _ (@Derivation.branch resolve n key ps row bits m s arm g Ps j rest d scope idle body next))
    {g t a} (p : TypesWith resolve d g t a) : motive_1 g t a p := by
  let P : ∀ x, Derivation resolve x → Prop
    | .tyAt c s' g x a, q => ∀ e : c = true, ∀ h : s' = d, motive_1 g x a (by subst c; subst s'; exact q)
    | .args s' g seen bs xs, q => ∀ h : s' = d, motive_2 g seen bs xs (h ▸ q)
    | .arms s' g n Ps k ps m cs, q => ∀ h : s' = d, motive_3 g n Ps k ps m cs (h ▸ q)
    | _, _ => True
  suffices h : ∀ x (q : Derivation resolve x), P x q from h _ p rfl rfl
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
    (var : ∀ {i S live} localAt, motive_1 _ _ _ _ (@Derivation.useVar Selected S i live (.placed D) localAt))
    (univ : ∀ {S live l}, motive_1 _ _ _ _ (@Derivation.useUniv Selected S live l (.placed D)))
    (pi : ∀ {b S a u e v live k} ask dom body,
      motive_1 _ _ _ _ dom → motive_1 _ _ _ _ body →
      motive_1 _ _ _ _ (@Derivation.usePi Selected b S a u e v live k (.placed D) ask dom body))
    (sigma : ∀ {b c S a u e v live} left right fst snd,
      motive_1 _ _ _ _ fst → motive_1 _ _ _ _ snd →
      motive_1 _ _ _ _ (@Derivation.useSigma Selected b S a c e u v live (.placed D) left right fst snd))
    (lam : ∀ {b S a u live e v k} ask dom body fits,
      motive_1 _ _ _ _ dom → motive_1 _ _ _ _ body →
      motive_1 _ _ _ _ (@Derivation.useLam Selected b S a u live e v k (.placed D) ask dom body fits))
    (redex : ∀ {b S a w live x v e u k} ask dom arg give ann val body fits,
      motive_1 _ _ _ _ ann → motive_1 _ _ _ _ val → motive_1 _ _ _ _ body →
      motive_1 _ _ _ _ (@Admit.redex D S b a x live v w e u k ask dom arg give ann val body fits))
    (app : ∀ {f k b a e S live u x v} regular fn head arg give,
      motive_1 _ _ _ _ head → motive_1 _ _ _ _ arg →
      motive_1 _ _ _ _ (@Derivation.useApp Selected f k b a e S live u x v (.placed D) regular fn head arg give))
    (pack : ∀ {b c l r S a w live x u y v} shape ann fst snd left right,
      motive_1 _ _ _ _ ann → motive_1 _ _ _ _ fst → motive_1 _ _ _ _ snd →
      motive_1 _ _ _ _ (@Derivation.usePack Selected S a b c l r w live x u y v (.placed D) shape ann fst snd left right))
    (split : ∀ {b c a e S live x u m w t v} subj ty val mot body fits,
      motive_1 _ _ _ _ val → motive_1 _ _ _ _ mot → motive_1 _ _ _ _ body →
      motive_1 _ _ _ _ (@Admit.split D S x b c a e live u m w t v subj ty val mot body fits))
    (fam : ∀ {key f S xs u live} found args filled,
      motive_2 _ _ _ _ _ args →
      motive_1 _ _ _ _ (@Derivation.useFam Selected key f S xs u live (.placed D) found args filled))
    (intro : ∀ {key f j row S live xs u} found tag args filled,
      motive_2 _ _ _ _ _ args →
      motive_1 _ _ _ _ (@Derivation.useIntro Selected key f j row S live xs u (.placed D) found tag args filled))
    (elim : ∀ {key f S m w live x u ps p bs} found paths count mot val arms,
      motive_1 _ _ _ _ mot → motive_1 _ _ _ _ val → motive_3 _ _ _ _ _ _ arms →
      motive_1 _ _ _ _ (@Derivation.useElim Selected key f S x m w live u ps p bs (.placed D) found paths count mot val arms))
    (nil : ∀ {S live}, motive_2 _ _ _ _ _ (@Derivation.useNil Selected S live (.placed D)))
    (cons : ∀ {S live x u b bs xs v} first give rest,
      motive_1 _ _ _ _ first → motive_2 _ _ _ _ _ rest →
      motive_2 _ _ _ _ _ (@Derivation.useCons Selected S live b x u bs xs v (.placed D) first give rest))
    (empty : ∀ {S live n key}, motive_3 _ _ _ _ _ _ (@Derivation.useEmpty Selected S live n key (.placed D)))
    (branch : ∀ {n key qs row bits m b S live arm u rest ps j} scope body next,
      motive_1 _ _ _ _ body → motive_3 _ _ _ _ _ _ next →
      motive_3 _ _ _ _ _ _ (@Derivation.useBranch Selected n key qs row bits m b S live arm u rest ps j (.placed D) scope body next))
    {s l t u} (p : Admit D s l t u) : motive_1 s l t u p := by
  let P : ∀ x, Derivation Selected x → Prop
    | .use s' s l t u, q => ∀ h : s' = .placed D, motive_1 s l t u (by subst s'; exact q)
    | .pass s' s l ms xs u, q => ∀ h : s' = .placed D, motive_2 s l ms xs u (by subst s'; exact q)
    | .bills s' s l n k cs ps, q => ∀ h : s' = .placed D, motive_3 s l n k cs ps (by subst s'; exact q)
    | _, _ => True
  suffices h : ∀ x (q : Derivation Selected x), P x q from h _ p rfl
  intro x q
  induction q with
  | useGlobal => intro h; cases h
  | useVar h0 => rintro rfl; exact var h0
  | useUniv => rintro rfl; exact univ
  | usePi h0 h1 h2 ih0 ih1 => rintro rfl; exact pi h0 h1 h2 (ih0 rfl) (ih1 rfl)
  | useSigma h0 h1 h2 h3 ih0 ih1 => rintro rfl; exact sigma h0 h1 h2 h3 (ih0 rfl) (ih1 rfl)
  | useLam h0 h1 h2 h3 ih0 ih1 => rintro rfl; exact lam h0 h1 h2 h3 (ih0 rfl) (ih1 rfl)
  | useRedex h0 h1 h2 h3 h4 h5 h6 h7 _ _ ih0 ih1 ih2 => intro h; cases h; exact redex h0 ⟨_,h1⟩ h2 h3 h4 h5 h6 h7 (ih0 rfl) (ih1 rfl) (ih2 rfl)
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
