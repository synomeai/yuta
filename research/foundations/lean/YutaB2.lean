import K11.Guarantee
import K10.Completion
import Tests.ZeroBoundaries

namespace Yuta.B2
open K10 K10.Z K1
namespace Local
variable {f x A C : Term 0} {B : Term 1} {q : K7.Plan 0} {b : Mode}

-- Exactly the parts of the provider needed by application.
def supply (b : Mode) (x : Term 0) := argument b (fun _ => scan .nil x)
def assemble (b : Mode) (q p : K7.Plan 0) := if live b then K7.Plan.app q p else q

theorem link (fc : contracts f = true)
    (ft : norm <$> inferWith norm .nil f = some (.pi k b A B))
    (fs : scan .nil f = some (u,q))
    (xc : contracts x = true) (xt : norm <$> inferWith norm .nil x = some (norm A))
    (xs : supply b x = some (v,p)) :
    check (.app f x) = some (inst B x,assemble b q p) := by
  unfold supply at xs
  simp [check,contracts,fc,xc,inferWith,ft,xt,scan,fs,xs,assemble,guard]

end Local

namespace Modules
open K11
abbrev Decl := Self.DeclF Mode
def replay (g : Public) (cs : List K7.Code) (ds : List Decl) :=
  ds.foldlM add (Object.mk g cs)

theorem suffix (g : Public) (ds : List Decl) (cs : List K7.Code) (o : Object)
    (ok : replay g cs ds = .ok o) :
    ∃ extra, o.codes = extra ++ cs ∧
      ∀ tail, replay g tail ds = .ok ⟨o.api, extra ++ tail⟩ := by
  induction ds generalizing g cs with
  | nil =>
    change Except.ok (ε := String) (Object.mk g cs) = .ok o at ok
    cases ok
    exact ⟨[],rfl,fun _ => rfl⟩
  | cons d ds ih =>
    cases e : compile g d with
    | error msg => simp [replay,List.foldlM,K11.add,e,Except.mapError,Bind.bind,Except.bind] at ok
    | ok a =>
      have h : replay (extend g a) (a.code.toList ++ cs) ds = .ok o := by
        simpa [replay,List.foldlM,K11.add,e,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure] using ok
      obtain ⟨more,r,t⟩ := ih _ _ h
      refine ⟨more ++ a.code.toList,by rw [r,List.append_assoc],?_⟩
      intro tail
      simpa [replay,List.foldlM,K11.add,e,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure] using
        t (a.code.toList ++ tail)
end Modules
end Yuta.B2

namespace Yuta.B2
open K10 K10.Z K1
namespace Local
theorem exactBoundary {f x A : Term 0} {B : Term 1} {b : Mode} {k : Calls}
    (ft : norm <$> inferWith norm .nil f = some (.pi k b A B)) :
    (check (.app f x)).isSome = true ↔
    contracts f = true ∧ contracts x = true ∧
    (norm <$> inferWith norm .nil x) = some (norm A) ∧
    (scan .nil f).isSome = true ∧ (supply b x).isSome = true := by
  generalize hx : (norm <$> inferWith norm .nil x) = z
  unfold supply
  cases z with
  | none => simp [check,contracts,inferWith,ft,hx,guard]
  | some c =>
    cases hf : contracts f <;> cases hc : contracts x <;>
      simp [check,contracts,inferWith,ft,hx,guard,hf,hc,scan]
    by_cases e : c = norm A
    · cases scan .nil f <;> cases argument b (fun _ => scan .nil x) <;> simp [e]
    · simp [e]
end Local

namespace Modules
open K11
theorem swap (g : Public) (a b : Entry g)
    (label : a.label = b.label) (mode : a.mode = b.mode) (ty : a.ty = b.ty)
    (ds : List Decl) (cs : List K7.Code) (x y : K7.Code) (o : Object)
    (ok : replay (extend g a) (x :: cs) ds = .ok o) :
    replay (extend g b) (y :: cs) ds = .ok
      ⟨o.api, o.codes.take (o.codes.length - cs.length - 1) ++ y :: cs⟩ := by
  have eq : extend g a = extend g b := by simp [extend,label,mode,ty]
  obtain ⟨more,h,e⟩ := suffix _ _ _ _ ok
  rw [← eq,e,h]
  have len : (more ++ x :: cs).length - cs.length - 1 = more.length := by simp; omega
  rw [len,List.take_left]
end Modules
end Yuta.B2

namespace Yuta.B2.Store
open K10 K10.Retry K10.Storage

structure LocalLaw (d : Device) where
  valid : d.State → Prop
  init : ∀ xs, valid (d.load xs) ∧ d.read (d.load xs) = xs
  step : ∀ s, valid s → ∀ x r, valid (d.step s x r) ∧
    d.read (d.step s x r) = d.read s ++ (if r then [x] else [])

variable {d e f : Device}
def unlimited (v : Storage.Verified) : LocalLaw v.device where
  valid _ := True
  init xs := ⟨trivial,v.law.initial xs⟩
  step s _ x r := ⟨trivial,by cases r <;> simp [v.law.append,v.law.refused]⟩

theorem batch (l : LocalLaw d) (x : Request) (rs : List Bool)
    (s : d.State) (ok : l.valid s) :
    l.valid (applyAll d x s rs) ∧
    d.read (applyAll d x s rs) = d.read s ++ writes x rs := by
  induction rs generalizing s with
  | nil => simpa [applyAll,writes] using ok
  | cons r rs ih =>
    obtain ⟨v,t⟩ := l.step s ok x r
    obtain ⟨w,u⟩ := ih _ v
    refine ⟨w,?_⟩
    change d.read (applyAll d x (d.step s x r) rs) = _
    rw [u,t]
    cases r <;> simp [writes]

theorem client (l : LocalLaw d) (b : Certificate) (host : Host) (xs : Records) :
    observe d b host xs =
      (Retry.execute b host).map (fun r => Observation.mk r (xs ++ r.journal)) := by
  unfold observe Retry.execute
  rw [linked]
  cases dispatch b host with
  | none => rfl
  | some t =>
    obtain ⟨tr,⟨z,m⟩⟩ := t
    simp only [Option.map_some,(batch l _ _ _ (l.init xs).1).2,(l.init xs).2]
    split <;> rfl

-- A client may branch on the observed history after each action.
inductive Test where
  | stop
  | act (x : Request) (r : Bool) (next : Records → Test)

def watch (d : Device) : Test → d.State → List Records
  | .stop,s => [d.read s]
  | .act x r k,s => d.read s :: watch d (k (d.read s)) (d.step s x r)

def Same (d e : Device) (s : d.State) (t : e.State) :=
  ∀ c, watch d c s = watch e c t

theorem exactRead (l : LocalLaw d) (m : LocalLaw e)
    (s : d.State) (t : e.State) (v : l.valid s) (w : m.valid t) :
    Same d e s t ↔ d.read s = e.read t := by
  constructor
  · intro h; simpa [watch] using h .stop
  · intro eq c
    induction c generalizing s t with
    | stop => simp [watch,eq]
    | act x r k ih =>
      obtain ⟨a,b⟩ := l.step s v x r
      obtain ⟨p,q⟩ := m.step t w x r
      simp only [watch,eq]
      exact congrArg (List.cons _) (ih _ _ _ a p (by rw [b,q,eq]))

structure Move (l : LocalLaw d) (m : LocalLaw e) where
  run : d.State → e.State
  safe : ∀ s, l.valid s → m.valid (run s) ∧ e.read (run s) = d.read s

variable {l : LocalLaw d} {m : LocalLaw e} {n : LocalLaw f}

def reload (l : LocalLaw d) (m : LocalLaw e) : Move l m :=
  ⟨fun s => e.load (d.read s),fun _ _ => m.init _⟩
def chain (a : Move l m) (b : Move m n) : Move l n where
  run s := b.run (a.run s)
  safe s v := by
    obtain ⟨p,q⟩ := a.safe _ v
    obtain ⟨r,t⟩ := b.safe _ p
    exact ⟨r,t.trans q⟩

theorem paths (a : Move l m) (b : Move m n) (c : Move l n)
    (s : d.State) (v : l.valid s) :
    Same f f ((chain a b).run s) (c.run s) :=
  (exactRead n n _ _ ((chain a b).safe s v).1 (c.safe s v).1).mpr
    (((chain a b).safe s v).2.trans (c.safe s v).2.symm)

def flagged : Device where
  State := Records × Bool
  load xs := (xs,true)
  read := Prod.fst
  step s x r := (if s.2 && r then s.1 ++ [x] else s.1,s.2)

def localFlag : LocalLaw flagged where
  valid s := s.2 = true
  init _ := ⟨rfl,rfl⟩
  step s v x r := by
    change s.2 = true at v
    exact ⟨v,by cases r <;> simp [flagged,v]⟩

def stale (s : flagged.State) : flagged.State := (s.1,false)
theorem staleNow (s : flagged.State) : flagged.read (stale s) = flagged.read s := rfl
theorem staleLater (x : Request) :
    ¬ Same flagged flagged (flagged.load []) (stale (flagged.load [])) := by
  intro h
  have z : [[],[x]] = [[],[]] := h (.act x true (fun _ => .stop))
  simp at z
theorem strict : ¬ Contract flagged := by
  intro h
  have z : ([] : Records) = [⟨0,0⟩] := h.append ([],false) ⟨0,0⟩
  contradiction
end Yuta.B2.Store

namespace Yuta.B2.Store
open K10 K10.Retry K10.Storage
variable {d e : Device}

-- The greatest region satisfying the step law can itself be derived.
def ideal : Test → Records → List Records
  | .stop,xs => [xs]
  | .act x r k,xs => xs :: ideal (k xs) (xs ++ (if r then [x] else []))

def Good (d : Device) (s : d.State) := ∀ c, watch d c s = ideal c (d.read s)

theorem sufficient (l : LocalLaw d) (s : d.State) (v : l.valid s) : Good d s := by
  intro c
  induction c generalizing s with
  | stop => rfl
  | act x r k ih =>
    obtain ⟨a,b⟩ := l.step _ v x r
    simp only [watch,ideal,ih _ _ a,b]

theorem necessary (s : d.State) (v : Good d s) (x : Request) (r : Bool) :
    Good d (d.step s x r) ∧
      d.read (d.step s x r) = d.read s ++ (if r then [x] else []) := by
  have ext (c : Test) :
      watch d c (d.step s x r) = ideal c (d.read s ++ (if r then [x] else [])) := by
    exact (List.cons.inj (v (.act x r (fun _ => c)))).2
  have eq := ext .stop
  simp only [watch,ideal,List.cons.injEq,and_true] at eq
  exact ⟨fun c => by rw [ext,eq],eq⟩

def canonical (l : LocalLaw d) : LocalLaw d where
  valid := Good d
  init xs := ⟨sufficient l _ (l.init xs).1,(l.init xs).2⟩
  step := necessary

theorem migrateIff (l : LocalLaw d) (s : d.State) (v : l.valid s) (t : e.State) :
    Same d e s t ↔ Good e t ∧ e.read t = d.read s := by
  have ok := sufficient l s v
  constructor
  · intro h
    have eq : e.read t = d.read s := by simpa [watch] using (h .stop).symm
    exact ⟨fun c => by rw [← h c,ok c,eq],eq⟩
  · rintro ⟨p,q⟩ c
    rw [ok c,p c,q]

theorem derive (d : Device) :
    Nonempty (LocalLaw d) ↔ ∀ xs c, watch d c (d.load xs) = ideal c xs := by
  constructor
  · rintro ⟨l⟩ xs c
    rw [sufficient l _ (l.init xs).1 c,(l.init xs).2]
  · intro h
    refine ⟨⟨Good d,?_,necessary⟩⟩
    intro xs
    have eq : d.read (d.load xs) = xs := by simpa [watch,ideal] using h xs .stop
    exact ⟨fun c => by rw [h,eq],eq⟩
end Yuta.B2.Store

namespace Yuta.B2.Rounds
open K11 K11.Guarantee
abbrev Round := Nat × Nat
def play : List (K7.Code × Round) → K7.Value → Option K7.Value
  | [],v => some v
  | (c,a,b)::xs,v => (invoke c a b v).bind (play xs)
def spec (xs : List Round) (v : K7.Value) :=
  xs.foldl (fun w r => mark r.2 (mark r.1 w)) v
theorem globalLaw (xs : List (K7.Code × Round)) (ok : ∀ x ∈ xs, Law x.1) (v : K7.Value) :
    play xs v = some (spec (xs.map Prod.snd) v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons h xs ih =>
    obtain ⟨c,a,b⟩ := h
    have ev : Law c := ok (c,a,b) (by simp)
    simp only [play,ev a b v,Option.bind_some]
    exact ih (fun x p => ok x (List.mem_cons_of_mem _ p)) _
end Yuta.B2.Rounds
#print axioms Yuta.B2.Local.exactBoundary
#print axioms Yuta.B2.Modules.swap
#print axioms Yuta.B2.Store.client
#print axioms Yuta.B2.Store.migrateIff
#print axioms Yuta.B2.Store.derive
#print axioms Yuta.B2.Rounds.globalLaw

namespace Yuta.B2.Collision
open K10 K10.Z K10.Z.Boundaries
-- A closed, inhabited higher-order consumer ignores the callback.
def ignoreFn : Term n :=
  .lam .once idx (.univ 1) (.lam .once shared (.pi .many lin (.var 0) fnTy) idFn)
def consumer (takeLocal : Bool) : Term 1 :=
  let m := if takeLocal then shared else idx
  let a := fields (n := 1) m m
  .app (.app ignoreFn a) (.lam .many lin a
    (.split (.var 0) fnTy (if takeLocal then .var 1 else .var 3)))
def closed (t : Term 1) : Term 0 := .lam .once shared fnTy t
def sig : Term 0 := .pi .once shared fnTy fnTy
def wrap (body : K7.Code) : K7.Code :=
  .app (.lam (.lam (.var 0))) (.lam (.split (.var 0) body))
def raw : K7.Code := .lam (wrap (.var 1))
def plug (t : Term 1) : Term 0 := sub (fun _ => idFn) t
def resultTy : Term 0 := fnTy
def good (t : Term 1) : Prop :=
  (check (closed t)).map Prod.fst = some sig ∧
  executable (closed t) = some raw ∧
  (check (plug t)).map Prod.fst = some resultTy
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem left : good (consumer true) := ⟨rfl,rfl,rfl⟩
theorem right : good (consumer false) := ⟨rfl,rfl,rfl⟩
theorem different :
    executable (plug (consumer true)) ≠ executable (plug (consumer false)) := by
  intro h
  have z : some (wrap (.var 1)) =
    some (wrap (.lam (.var 0))) := h
  cases z
theorem noLink :
    ¬∃ link : Term 0 → Option K7.Code → Option K7.Code → Option K7.Code,
      ∀ t, good t → link sig (executable (closed t)) (executable idFn) = executable (plug t) := by
  rintro ⟨_,h⟩
  apply different
  rw [← h _ left,← h _ right,left.2.1,right.2.1]
end Yuta.B2.Collision
#print axioms Yuta.B2.Collision.noLink

namespace Yuta.B2.Collision
open K10 K10.Z K10.Z.Boundaries
def withBit (localField : Bool) (lib : Option K7.Code) : Option K7.Code :=
  if localField then some (wrap (.var 1)) else lib.map wrap
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem oneBit (b : Bool) :
    withBit b (executable idFn) = executable (plug (consumer b)) := by cases b <;> rfl
theorem mustDistinguish {S : Type} (save : Bool → S) (link : S → Option K7.Code)
    (ok : ∀ b, link (save b) = executable (plug (consumer b))) : save true ≠ save false := by
  intro eq
  apply different
  rw [← ok,← ok,eq]
theorem runBoth (b : Bool) (v : Nat) :
    (executable (plug (consumer b))).bind
      (fun c => K7.run 16 [.atom v] (.app c (.var 0))) = some (.atom v) := by
  cases b <;> rfl
end Yuta.B2.Collision
#print axioms Yuta.B2.Collision.left
#print axioms Yuta.B2.Collision.right
#print axioms Yuta.B2.Collision.runBoth
