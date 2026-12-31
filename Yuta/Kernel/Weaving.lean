import Yuta.Kernel.SigMap
import Yuta.Kernel.NormalForm

/-! Linking as a morphism, computed. A part is checked once, with its holes
unknown. `weave` then puts it into a larger environment: every declaration of
the part is sent to a global or to a closed term, and only the conditions of a
morphism are tested. No body is inferred again. `Weave.lean` proves that this
is enough. -/
namespace Yuta.Metatheory
open Yuta.Term

/-- The environment built so far. `table` sends its own definitions to their
unfolded bodies, or to themselves when they stay folded. `images` is the
action on the part that is being added. -/
structure Weaving where
  env : Env
  table : List (String × Expr) := []
  images : List (String × Expr) := []

def place (φ : String → String) (images : List (String × Expr)) : SigMap :=
  ⟨φ,fun k => (images.lookup k).getD (.global k)⟩

def agree (a b : Expr) : E Unit := if a == b then .ok () else same a b

/-- Whether a declaration was given the body `t`, perhaps written differently. -/
def sameBody (ds : List (String × Expr)) : Source → Expr → E Unit
  | .definition u,t => if u == t then .ok () else agree (expand ds u) (expand ds t)
  | _,_ => .error "not a definition"

/-- Whether a term names a global in `ks`. -/
def mentions (ks : String → Bool) : Expr → Bool
  | .univ _ | .var _ => false
  | .global key => ks key
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => mentions ks a || mentions ks t
  | .app f x => mentions ks f || mentions ks x
  | .pack s x y | .split s x y => mentions ks s || mentions ks x || mentions ks y
  | .fam _ xs | .intro _ _ xs => (xs.map (mentions ks)).any id
  | .elim _ _ m bs x => mentions ks m || (bs.map (mentions ks)).any id || mentions ks x

/-- How the names of a part are read. -/
structure Reading where
  fam : String → String := id
  /-- Types without known constructors. -/
  hidden : String → Bool := fun _ => false
  /-- The global that fills a hole. -/
  fills : List (String × String) := []
  /-- Definitions that stay names inside others. -/
  folded : String → Bool := fun _ => false
  /-- Laws whose proofs are checked without counting. Nothing counted may
  name one. -/
  free : String → Bool := fun _ => false

/-- Add one declaration of a part. -/
def weaveOne (r : Reading) (s : Weaving) (a : Entry) : E Weaving :=
  let θ := place r.fam s.images
  let ty := θ.act a.binding.ty
  if !avoids r.hidden a.binding.ty then .error s!"{a.name} depends on what fills a hidden type" else
  match a.source with
  | .definition body =>
    if !avoids r.hidden body then .error s!"{a.name} depends on what fills a hidden type" else
    let t := θ.act body
    if !r.free a.name && (mentions r.free ty || mentions r.free t) then
      .error s!"{a.name} uses a law whose proof does not count single-use values" else
    match s.env.globals.find? (·.name == a.name) with
    | some b =>
      -- Two parts may contain the same declaration, but not two under one name.
      -- They may have written it differently: where one part had a hole, the
      -- other knew what fills it.
      match if b.binding.mode == a.binding.mode then agree b.binding.ty ty else .error "" with
      | .error _ => .error s!"{a.name} has two different meanings"
      | .ok _ =>
        match sameBody s.table b.source t with
        | .error _ => .error s!"{a.name} has two different meanings"
        | .ok _ => .ok {s with images := (a.name,.global a.name)::s.images}
    | none =>
      let stays := r.folded a.name || r.free a.name
      match if stays then agree ty (expand s.table ty) else .ok () with
      | .error m => .error m
      | .ok _ => .ok {
        env := {s.env with globals := ⟨a.name,⟨a.binding.mode,ty⟩,.definition t⟩::s.env.globals}
        table := (a.name,if stays then .global a.name else expand s.table t)::s.table
        images := (a.name,.global a.name)::s.images}
  | _ =>
    match r.fills.lookup a.name with
    | none => .error s!"nothing fills {a.name}"
    | some key =>
      match s.env.globals.find? (·.name == key) with
      | none => .error s!"nothing fills {a.name}"
      | some b =>
        if b.binding.mode != a.binding.mode then .error s!"{key} is used differently from {a.name}" else
        match agree (expand s.table b.binding.ty) ty with
        | .error m => .error m
        | .ok _ => .ok {s with images := (a.name,expand s.table (.global b.name))::s.images}

def weaveAll (r : Reading) : List Entry → Weaving → E Weaving
  | [],s => .ok s
  | a::as,s => match weaveOne r s a with
    | .ok s => weaveAll r as s
    | .error m => .error m

/-- Families correspond when their indices and constructors do. The first test
is about sharing, which the typing judgment does not record: what may be copied before
linking may be copied afterwards (`Sharing.lean`). -/
def familiesMatch (r : Reading) (d e : Env) : Bool :=
  let θ : SigMap := ⟨r.fam,.global⟩
  (d.data.all fun k => e.data.contains (r.fam k)) && d.families.all fun (k,_,f) => match e.families.lookup (r.fam k) with
    | none => false
    | some (_,g) => g.indices == f.indices.map θ.act &&
        (if r.hidden k then f.rows.isEmpty else g.rows == f.rows.map θ.row)

/-- Add a whole part. The families of `s.env` must be there already. -/
def weave (r : Reading) (d : Env) (s : Weaving) : E Weaving :=
  if familiesMatch r d s.env then weaveAll r d.globals.reverse {s with images := []}
  else .error "a type does not match what fills it"

/-! Checking one part. This is `Env.audit`, except that the proof of a free law
is inferred where nothing is consumed. -/

def surveyOne (free : String → Bool) (d : Env) (a : Entry) : E Env :=
  if free a.name then
    match d.extend {a with source := .external} with
    | .error m => .error m
    | .ok _ => match a.source with
      | .definition body => match infer d limit false [] body with
        | .error m => .error m
        | .ok p => match same p.ty a.binding.ty with
          | .error m => .error m
          | .ok _ => .ok {d with globals := a::d.globals}
      | _ => .ok {d with globals := a::d.globals}
  else
    if mentions free a.binding.ty || (match a.source with | .definition body => mentions free body | _ => false) then
      .error s!"{a.name} uses a law whose proof does not count single-use values"
    else d.extend a

def surveyAll (free : String → Bool) : List Entry → Env → E Env
  | [],d => .ok d
  | a::as,d => match surveyOne free d a with
    | .ok d => surveyAll free as d
    | .error m => .error m

def survey (free : String → Bool) (d : Env) : E Unit :=
  match ({d with globals := []} : Env).audit true with
  | .error m => .error m
  | .ok _ => match surveyAll free d.globals.reverse {d with globals := []} with
    | .error m => .error m
    | .ok _ => .ok ()

/-! Linking may need more than the parts contain: a filler with type parameters
is made at the types of its user. Such types and definitions are checked where
they are added. -/

/-- Take the families of `d`, which keep every family that was there. -/
def widen (d : Env) (s : Weaving) : E Weaving :=
  if s.env.data.all d.data.contains && s.env.families.all fun (k,_,f) => match d.families.lookup k with
      | none => false
      | some (_,g) => g == f then
    match ({d with globals := []} : Env).audit true with
    | .error m => .error m
    | .ok _ => .ok {s with env := {d with globals := s.env.globals}}
  else .error "a type changed while linking"

/-- Check one new definition, and add it. -/
def adopt (r : Reading) (s : Weaving) (a : Entry) : E Weaving :=
  match surveyOne r.free s.env a with
  | .error m => .error m
  | .ok _ => weaveOne {r with fam := id, hidden := fun _ => false} {s with images := []} a

def adoptAll (r : Reading) : List Entry → Weaving → E Weaving
  | [],s => .ok s
  | a::as,s => match adopt r s a with
    | .ok s => adoptAll r as s
    | .error m => .error m

/-! Filling one hole. The filler is checked against the type of the hole, with
only older declarations in sight. Nothing that names the hole is touched, so
holes can be filled in any order, and by different authors at once. -/

def fillIn (free : String → Bool) (d : Env) (key : String) (x : Expr) : List Entry → E (List Entry)
  | [] => .error s!"there is no hole {key}"
  | a::es =>
    if a.name == key then
      match a.source with
      | .definition _ => .error s!"{key} is filled already"
      | _ => match surveyOne free {d with globals := es} {a with source := .definition x} with
        | .error m => .error m
        | .ok _ => .ok ({a with source := .definition x}::es)
    else match fillIn free d key x es with
      | .error m => .error m
      | .ok es => .ok (a::es)

def fillOne (free : String → Bool) (d : Env) (key : String) (x : Expr) : E Env :=
  match fillIn free d key x d.globals with
  | .error m => .error m
  | .ok es => .ok {d with globals := es}

end Yuta.Metatheory
