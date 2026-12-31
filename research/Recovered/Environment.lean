import Yuta.Kernel.ComputeSoundness
import Yuta.Surface.World

/-! Agreement on free variables preserves readback, including the result at
each depth bound. Equality of closures themselves would be too strong. -/
namespace Research.Environment
open Yuta.Term Yuta.Term.Val Yuta.Metatheory

def look (g : List Val) (i : Nat) : Val := (g[i]?).getD (.free (i-g.length))

def mark (i : Nat) : Yuta.Metatheory.Sub := fun j => if j = i then .univ 0 else .var j

theorem upMark (i) : up (mark i) = mark (i+1) := by
  funext j; cases j with
  | zero => simp [mark,up]
  | succ j => by_cases h : j = i <;> simp [mark,up,h,lift,mapVars]

theorem marked (i t) : Surface.uses i t = true ↔ run (mark i) t ≠ t := by
  have e : atDepth (mark i) = fun d j => if j == i then .univ 0 else .var (j+d) := by
    funext d j
    by_cases h : j = i <;> simp [atDepth,mark,h,lift,mapVars]
  simp [Surface.uses,Surface.anyVar,run,e]

def Env (r : Val → Val → Prop) (g h : List Val) (t : Expr) :=
  ∀ i, run (mark i) t ≠ t → r (look g i) (look h i)

inductive Rel : Val → Val → Prop where
  | free : Rel (.free i) (.free i)
  | level : Rel (.level i) (.level i)
  | global : Rel (.global k) (.global k)
  | univ : Rel (.univ i) (.univ i)
  | fn : Env Rel g h a → (∀ i, run (mark (i+1)) t ≠ t → Rel (look g i) (look h i)) →
      Rel (.fn g k b a t) (.fn h k b a t)
  | pi : Env Rel g h a → (∀ i, run (mark (i+1)) t ≠ t → Rel (look g i) (look h i)) →
      Rel (.pi g k b a t) (.pi h k b a t)
  | sigma : Env Rel g h a → (∀ i, run (mark (i+1)) t ≠ t → Rel (look g i) (look h i)) →
      Rel (.sigma g k b a t) (.sigma h k b a t)
  | app : Rel f f' → Rel x x' → Rel (.app f x) (.app f' x')
  | pair : Rel s s' → Rel x x' → Rel y y' → Rel (.pair s x y) (.pair s' x' y')
  | fam : Yuta.Paired Rel xs ys → Rel (.fam k xs) (.fam k ys)
  | node : Yuta.Paired Rel xs ys → Rel (.node k j xs) (.node k j ys)
  | split : Rel x y →
      (∀ i, run (mark (i+1)) m ≠ m → Rel (look g i) (look h i)) →
      (∀ i, run (mark (i+2)) t ≠ t → Rel (look g i) (look h i)) →
      Rel (.split x g m t) (.split y h m t)
  | elim : Env Rel g h m → (∀ b ∈ bs, Env Rel g h b) → Rel x y →
      Rel (.elim g k p m bs x) (.elim h k p m bs y)

theorem lookCons (g x i) : look (x::g) (i+1) = look g i := by simp [look]

theorem lookSelf {g} (h : Yuta.Paired Rel g g) (i) : Rel (look g i) (look g i) := by
  induction g generalizing i with
  | nil => simp [look]; exact .free
  | cons a g ih =>
    cases h with
    | cons p q =>
      cases i with
      | zero => exact p
      | succ i => rw [lookCons]; exact ih q i

theorem relSelf (v) : Rel v v := by
  induction v using Val.rec (motive_2 := fun g => Yuta.Paired Rel g g) with
  | fn _ _ _ _ _ h | pi _ _ _ _ _ h | sigma _ _ _ _ _ h =>
    constructor <;> exact fun i _ => lookSelf h i
  | split _ _ _ _ a h => exact .split a (fun i _ => lookSelf h i) (fun i _ => lookSelf h i)
  | elim _ _ _ _ _ _ h a => exact .elim (fun i _ => lookSelf h i) (fun _ _ i _ => lookSelf h i) a
  | _ => constructor <;> assumption

abbrev On := Env Rel
def Below (n : Nat) (g h : List Val) (t : Expr) :=
  ∀ i, run (mark (i+n)) t ≠ t → Rel (look g i) (look h i)

theorem cons {n g h t x y} (a : Rel x y) (e : Below (n+1) g h t) :
    Below n (x::g) (y::h) t := by
  intro i p
  cases i with
  | zero => exact a
  | succ i =>
    rw [lookCons,lookCons]
    apply e i
    rwa [show i+(n+1) = i.succ+n by omega]

theorem extract {g h t u n} (e : On g h t)
    (p : ∀ i, run (mark i) t = t → run (mark (i+n)) u = u) : Below n g h u :=
  fun i a => e i (fun b => a (p i b))

theorem mapped {xs : List Expr} {f : Expr → Expr} (e : xs.map f = xs) {x} (m : x ∈ xs) :
    f x = x := List.map_eq_map_iff.mp (e.trans (List.map_id xs).symm) x m

inductive Same {α : Type} (r : α → α → Prop) : E α → E α → Prop where
  | err : Same r (.error e) (.error e)
  | ok : r x y → Same r (.ok x) (.ok y)

theorem Same.bind {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {a b : E α} {f g : α → E β} (p : Same r a b) (q : ∀ x y, r x y → Same s (f x) (g y)) :
    Same s (a >>= f) (b >>= g) := by
  cases p with
  | err => exact .err
  | ok h => exact q _ _ h

def Ev (n) := ∀ {g h t}, On g h t → Same Rel (eval n g t) (eval n h t)
def Disp (n) := ∀ {g h m bs x y k p}, On g h m → (∀ b ∈ bs, On g h b) → Rel x y →
  Same Rel (dispatch n g k p m bs x) (dispatch n h k p m bs y)

theorem calls {n f f' x y} (ev : Ev n) (a : Rel f f') (b : Rel x y) :
    Same Rel (call (eval n) f x) (call (eval n) f' y) := by
  cases a <;> first | exact .ok (.app (by constructor <;> assumption) b)
                    | exact ev (cons (n := 0) b (by assumption))

theorem eachEv {n g h} {xs : List Expr} (ev : Ev n) (e : ∀ t ∈ xs, On g h t) :
    Same (Yuta.Paired Rel) (xs.mapM (eval n g)) (xs.mapM (eval n h)) := by
  induction xs with
  | nil => exact .ok .nil
  | cons t ts ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (ev (e t (.head _))).bind fun _ _ a =>
      (ih (fun u m => e u (.tail _ m))).bind fun _ _ b => .ok (.cons a b)

theorem feedEv {n f f' xs ys} {a b : Val → E Val} (ev : Ev n)
    (again : ∀ x y, Rel x y → Same Rel (a x) (b y)) (args : Yuta.Paired Rel xs ys) (bits)
    (q : Rel f f') :
    Same Rel (feed (call (eval n)) a f (xs.zip bits)) (feed (call (eval n)) b f' (ys.zip bits)) := by
  induction args generalizing bits f f' with
  | nil => exact .ok q
  | cons r _ ih =>
    cases bits with
    | nil => exact .ok q
    | cons bit bits =>
      cases bit <;> simp only [List.zip_cons_cons,feed]
      · exact (calls ev q r).bind fun _ _ z => ih bits z
      · exact (calls ev q r).bind fun _ _ z =>
          (again _ _ r).bind fun _ _ w => (calls ev z w).bind fun _ _ a => ih bits a

theorem dispatchNext {n} (ev : Ev n) (dis : Disp n) : Disp (n+1) := by
  intro g h m bs x y k p a b q
  rw [Val.dispatch,Val.dispatch]
  cases q <;> try exact .ok (.elim a b (by constructor <;> assumption))
  rename_i xs ys key j args
  have len := args.size
  simp only [dispatchLayer,len]
  cases r : arm k key p bs j ys.length with
  | none => exact .ok (.elim a b (.node args))
  | some pair =>
    obtain ⟨t,bits⟩ := pair
    have mem : t ∈ bs := List.mem_of_getElem? (Compute.armSome r).2.1
    exact (ev (b t mem)).bind fun _ _ w => feedEv ev (fun _ _ => dis a b) args bits w

theorem evalNext {n} (ev : Ev n) (dis : Disp n) : Ev (n+1) := by
  intro g h t e
  rw [eval,eval]
  cases t <;> simp only [evalLayer]
  case var i => exact .ok (e i (by simp [mark]))
  case global => exact .ok .global
  case univ => exact .ok .univ
  case lam | pi | sigma =>
    apply Same.ok; constructor
    · apply extract (n := 0) e; intro i r; simp [upMark] at r; exact r.1
    · apply extract (n := 1) e; intro i r; simp [upMark] at r; exact r.2
  case fam | intro =>
    refine (eachEv ev (g := g) (h := h) ?_).bind fun _ _ a => .ok (by constructor; exact a)
    intro u m
    apply extract (n := 0) e
    intro i r; simp at r; exact mapped r m
  case app f x =>
    have l : On g h f := extract (n := 0) e (by intro i r; simp at r; exact r.1)
    have r : On g h x := extract (n := 0) e (by intro i r; simp at r; exact r.2)
    exact (ev l).bind fun _ _ u => (ev r).bind fun _ _ v => calls ev u v
  case pack s x y =>
    have a : On g h s := extract (n := 0) e (by intro i r; simp at r; exact r.1)
    have b : On g h x := extract (n := 0) e (by intro i r; simp at r; exact r.2.1)
    have c : On g h y := extract (n := 0) e (by intro i r; simp at r; exact r.2.2)
    exact (ev a).bind fun _ _ u => (ev b).bind fun _ _ v =>
      (ev c).bind fun _ _ w => .ok (.pair u v w)
  case split x m t =>
    have a : On g h x := extract (n := 0) e (by intro i r; simp [upMark] at r; exact r.1)
    have b : Below 1 g h m := extract e (by intro i r; simp [upMark] at r; exact r.2.1)
    have c : Below 2 g h t := extract e (by intro i r; simp [upMark] at r; exact r.2.2)
    refine (ev a).bind ?_
    intro _ _ w
    cases w <;> try exact .ok (.split (by constructor <;> assumption) b c)
    rename_i _ u v
    exact ev (cons (n := 0) v (cons u c))
  case elim k p m bs x =>
    have a : On g h x := extract (n := 0) e (by intro i r; simp at r; exact r.2.2)
    have b : On g h m := extract (n := 0) e (by intro i r; simp at r; exact r.1)
    have c : ∀ t ∈ bs, On g h t := by
      intro t mem
      apply extract (n := 0) e
      intro i r; simp at r; exact mapped r.2.1 mem
    exact (ev a).bind fun _ _ w => dis b c w

theorem simulation (n) : Ev n ∧ Disp n := by
  induction n with
  | zero =>
    constructor
    · intro g h t e; rw [eval,eval]; exact .err
    · intro g h m bs x y k p a b q; rw [Val.dispatch,Val.dispatch]; exact .err
  | succ _ ih => exact ⟨evalNext ih.1 ih.2,dispatchNext ih.1 ih.2⟩

def Read (n) := ∀ {x y}, Rel x y → ∀ d, readback n d x = readback n d y

theorem shut {n g h t} (r : Read n) (a : On g h t) (d) :
    (eval n g t >>= readback n d) = (eval n h t >>= readback n d) := by
  have hq := (simulation n).1 a
  generalize eval n g t = l, eval n h t = w at *
  cases hq with
  | err => rfl
  | ok w => exact r w d

theorem listRead {n xs ys} (r : Read n) (a : Yuta.Paired Rel xs ys) (d) :
    xs.mapM (readback n d) = ys.mapM (readback n d) := by
  induction a with
  | nil => rfl
  | cons v _ ih => rw [List.mapM_cons,List.mapM_cons,r v d,ih]

theorem armsRead {n g h} {bs : List Expr} (r : Read n) (a : ∀ b ∈ bs, On g h b) (d) :
    bs.mapM (fun b => eval n g b >>= readback n d) =
      bs.mapM (fun b => eval n h b >>= readback n d) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.mapM_cons,List.mapM_cons,shut r (a b (.head _)),ih (fun _ m => a _ (.tail _ m))]

theorem readEq (n) : Read n := by
  induction n with
  | zero => intro x y w d; rw [readback,readback]
  | succ n ih =>
    intro x y w d
    rw [readback,readback]
    cases w <;> simp only [readLayer] <;> try rfl
    case fn a b | pi a b | sigma a b =>
      rw [shut ih a,shut ih (cons (n := 0) (.level (i := d)) b)]
    case app f x => rw [ih f,ih x]
    case pair s x y => rw [ih s,ih x,ih y]
    case fam v | node v => rw [listRead ih v]
    case split x m b =>
      rw [ih x,shut ih (cons (n := 0) (.level (i := d)) m)]
      have h := shut ih (cons (n := 0) (.level (i := d+1)) (cons (.level (i := d)) b)) (d+2)
      congr 1
      funext u
      congr 1
      funext z
      simpa only [bind_assoc] using congrArg (fun a : E Expr => a >>= fun t => pure (Expr.split u z t)) h
    case elim m bs x => rw [shut ih m,armsRead ih bs,ih x]

theorem trimmed {n g g' t v} (same : ∀ i, Surface.uses i t = true → look g i = look g' i)
    (h : eval n g t = .ok v) :
    ∃ v', eval n g' t = .ok v' ∧ ∀ m d u, readback m d v = .ok u ↔ readback m d v' = .ok u := by
  have a : On g g' t := by
    intro i p
    rw [same i ((marked i t).mpr p)]
    exact relSelf _
  have w := (simulation n).1 a
  rw [h] at w
  generalize eval n g' t = z at *
  cases w with
  | ok r => exact ⟨_,rfl,fun m d u => by rw [readEq m r d]⟩

#print axioms trimmed
end Research.Environment
