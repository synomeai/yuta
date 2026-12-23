import Std
namespace CompletionAlgebra
variable {A B C H : Type}

def Le (p q : A → Prop) := ∀ a, p a → q a

-- The semantic relation is a parameter of the invariant, not an oracle.
structure Band (r : A → Prop) where
  lo : A → Prop
  hi : A → Prop
  sound : Le lo r
  cover : Le r hi

variable {r s : A → Prop}
def Band.pin (b : Band r) (p : A → Prop) : Band (fun a => r a ∧ p a) :=
  ⟨fun a => b.lo a ∧ p a, fun a => b.hi a ∧ p a,
   fun a h => ⟨b.sound a h.1,h.2⟩, fun a h => ⟨b.cover a h.1,h.2⟩⟩

def Band.neg (b : Band r) : Band (fun a => ¬ r a) :=
  ⟨fun a => ¬ b.hi a, fun a => ¬ b.lo a,
   fun a h x => h (b.cover a x),fun a h x => h (b.sound a x)⟩

def project (v : A → B) (r : A → Prop) (y : B) := ∃ a, r a ∧ v a = y

def Band.view (b : Band r) (v : A → B) : Band (project v r) :=
  ⟨project v b.lo,project v b.hi,
   fun _ ⟨a,h,e⟩ => ⟨a,b.sound a h,e⟩,fun _ ⟨a,h,e⟩ => ⟨a,b.cover a h,e⟩⟩

theorem forced (b : Band r) (v : A → B) (y : B) (w : ∃ a, b.lo a)
    (all : ∀ a, b.hi a → v a = y) :
    project v r y ∧ ∀ z, project v r z → z = y := by
  obtain ⟨a,h⟩ := w
  exact ⟨⟨a,b.sound a h,all a (b.cover a (b.sound a h))⟩,
    fun z ⟨i,k,e⟩ => e.symm.trans (all i (b.cover i k))⟩

-- k. Retain the shared intermediate choice until the join.
def link (p : A × H → Prop) (q : H × B → Prop) (z : A × B) :=
  ∃ h, p (z.1,h) ∧ q (h,z.2)

def connect {p : A × H → Prop} {q : H × B → Prop}
    (x : Band p) (y : Band q) : Band (link p q) :=
  ⟨link x.lo y.lo, link x.hi y.hi,
    fun _ ⟨h,l,r'⟩ => ⟨h,x.sound _ l,y.sound _ r'⟩,
    fun _ ⟨h,l,r'⟩ => ⟨h,x.cover _ l,y.cover _ r'⟩⟩

theorem associative (p : A × H → Prop) (q : H × B → Prop)
    (t : B × C → Prop) (z : A × C) :
    link (link p q) t z ↔ link p (link q t) z :=
  ⟨fun ⟨b,⟨h,x,y⟩,w⟩ => ⟨h,x,b,y,w⟩,fun ⟨h,x,b,y,w⟩ => ⟨b,⟨h,x,y⟩,w⟩⟩

theorem premature :
    let p : Unit × Bool → Prop := fun z => z.2 = true
    let q : Bool × Unit → Prop := fun z => z.1 = false
    project Prod.fst p () ∧ project Prod.snd q () ∧ ¬ link p q ((),()) :=
  ⟨⟨((),true),rfl,rfl⟩,⟨(false,()),rfl,rfl⟩,fun ⟨_,l,r'⟩ => Bool.false_ne_true (r'.symm.trans l)⟩

-- l. Fixed contexts, plus migration between evidence spaces.
theorem sufficient (old : Band r) (new : Band s) (h : Le old.hi new.lo) : Le r s :=
  fun a ok => new.sound a (h a (old.cover a ok))

theorem refute (old : Band r) (new : Band s)
    (a : A) (ok : old.lo a) (bad : ¬ new.hi a) : ¬ Le r s :=
  fun h => bad (new.cover a (h a (old.sound a ok)))

def replaceable (old : A → B → Prop) (new : A → C → Prop) :=
  ∀ a, (∃ b, old a b) → ∃ c, new a c

def migrate (old : A → B → Prop) (new : A → C → Prop) (f : A → B → C) :=
  ∀ a b, old a b → new a (f a b)

theorem transfer {old : A → B → Prop} {new : A → C → Prop} {f : A → B → C}
    (h : migrate old new f) : replaceable old new :=
  fun a ⟨b,v⟩ => ⟨f a b,h a b v⟩

theorem stale :
    let old : Unit → Bool → Prop := fun _ b => b = false
    let new : Unit → Bool → Prop := fun _ b => b = true
    replaceable old new ∧ ¬ migrate old new (fun _ b => b) :=
  ⟨fun _ _ => ⟨true,rfl⟩,fun k => Bool.false_ne_true (k () false rfl)⟩

-- Environment-specific witnesses need not give a uniform migration.
theorem hidden :
    replaceable (fun _ : Bool => fun _ : Unit => True) (fun a b => a = b) ∧
    ¬ ∃ f : Unit → Bool, ∀ a : Bool, a = f () :=
  ⟨fun a _ => ⟨a,rfl⟩, fun ⟨_,h⟩ => Bool.false_ne_true ((h false).trans (h true).symm)⟩

end CompletionAlgebra

namespace CompletionAlgebra
variable {A B C H : Type}

-- Restoring a private intermediate by existential search is only valid
-- locally. A globally shared choice must witness both obligations.
theorem shareFirst (p q : A → H → Prop) (a : A) :
    (∃ h, p a h ∧ q a h) → (∃ h, p a h) ∧ (∃ h, q a h) :=
  fun ⟨h,l,r⟩ => ⟨⟨h,l⟩,⟨h,r⟩⟩

-- Exchanges compose through an independent client when witnesses are
-- preserved at the boundary. H must include any shared state or identity.
theorem client {p p' : A × H → Prop} {q q' : H × B → Prop}
    (left : Le p p') (right : Le q q') : Le (link p q) (link p' q') :=
  fun _ ⟨h,l,r⟩ => ⟨h,left _ l,right _ r⟩

-- With shared public intermediate h, a migration of that intermediate
-- requires a coordinated proof on both sides.
theorem coordinated {K : Type} {p : A × H → Prop} {q : H × B → Prop}
    {p' : A × K → Prop} {q' : K × B → Prop} (f : H → K)
    (left : ∀ a h, p (a,h) → p' (a,f h))
    (right : ∀ h b, q (h,b) → q' (f h,b)) : Le (link p q) (link p' q') :=
  fun _ ⟨h,l,r⟩ => ⟨f h,left _ _ l,right _ _ r⟩

theorem singletonWithoutWitness :
    ∃ hi : Bool → Prop, (∃ b, hi b ∧ ∀ c, hi c → c = b) ∧ Le (fun _ => False) hi ∧
      ¬ ∃ b, (fun _ : Bool => False) b :=
  ⟨(· = true),⟨true,rfl,fun _ e => e⟩,fun _ h => h.elim,fun ⟨_,h⟩ => h⟩

end CompletionAlgebra
