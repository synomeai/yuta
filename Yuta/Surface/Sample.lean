import Yuta.Surface.Link

/-! Small closed values, to look for an input where a law is false. A law that
survives is not proved by this; one that fails has a counterexample. -/
namespace Surface
open UK2 UK2.Expr

/-- How many values of one type are listed. A value left out can only hide a
counterexample. -/
def few : Nat := 40

/-- Missing observations never establish an index equality. -/
def agreeOnIndex (x y : E Expr) : Bool :=
  match x,y with
  | .ok a,.ok b => a == b
  | _,_ => false

mutual
/-- Closed values of a closed type with at most `n` constructors inside each
other. Functions are not listed. -/
partial def valuesOf (d : UK2.Env) (n : Nat) (a : Expr) : List Expr :=
  match n,compute a with
  | n+1,.ok (.fam k ix) => match d.families.lookup k with
    | none => []
    | some (_,f) =>
      (f.rows.zipIdx.flatMap fun (row,j) => ((fieldsOf d n k row.fields [[]]).filter fun xs =>
        row.result.length == ix.length && (row.result.zip ix).all fun (r,i) =>
          agreeOnIndex (compute (subst xs r)) (compute i)).map fun xs =>
          .intro k j xs.reverse).take few
  | _,.ok s@(.sigma _ _ x t) =>
    let us := valuesOf d n x
    (us.flatMap fun u => ((valuesOf d n (subst [u] t)).take (max 3 (few / us.length))).map (.pack s u ·)).take few
  | _,_ => []

/-- Every field varies, also when not every combination is listed. -/
partial def fieldsOf (d : UK2.Env) (n : Nat) (k : String) : List Field → List (List Expr) → List (List Expr)
  | [],done => done
  | f::fs,done => fieldsOf d n k fs
      ((done.flatMap fun xs => ((valuesOf d n (subst xs (f.binding k).ty)).take (max 3 (few / done.length))).map (· :: xs)).take (4 * few))
end

/-- Whether a normal term is a value all the way down, with nothing unknown. -/
partial def isValue : Expr → Bool
  | .intro _ _ xs => xs.all isValue
  | .pack _ x y => isValue x && isValue y
  | _ => false

/-- Whether a closed proposition holds, where that can be computed. -/
partial def holds (d : UK2.Env) (n : Nat) (p : Expr) : Option Bool :=
  match compute p with
  | .ok (.fam k ix) =>
    if !isEq k then if (valuesOf d n (.fam k ix)).isEmpty then none else some true else
    match ix.reverse with
    | y::x::_ => if x == y then some true else if isValue x && isValue y then some false else none
    | _ => none
  | .ok (.pi _ _ a t) =>
    let isEquation := match a with | .fam k _ => isEq k | _ => false
    -- A premise that is false asks for nothing.
    if isEquation then match holds d n a,(valuesOf d (n+1) a).head? with
      | some false,_ => some true
      | some true,some e => holds d n (subst [e] t)
      | _,_ => none
    else
      let rest := (valuesOf d n a).map fun x => holds d n (subst [x] t)
      if rest.any (· == some false) then some false else none
  | .ok (.sigma _ _ a t) =>
    match holds d n a with
    | some false => some false
    | _ => if (valuesOf d n a).any fun x => holds d n (subst [x] t) == some true then some true else none
  | _ => none

/-- Inputs of a law for which it is false. -/
partial def refute (w : World) (f : FnInfo) (n : Nat := 3) : Option (List Expr) :=
  go 400 (compute (expand w.defs f.ty)) f.names.length []
where
  go (width : Nat) (ty : Except String Expr) : Nat → List Expr → Option (List Expr)
    | 0,xs => match ty with
      | .ok p => if holds w.env n p == some false then some xs.reverse else none
      | _ => none
    | k+1,xs => match ty with
      | .ok (.pi _ _ a t) =>
        let vs := (valuesOf w.env n a).take width
        vs.findSome? fun v => go (max 4 (width / max 1 vs.length)) (compute (subst [v] t)) k (v::xs)
      | _ => none

/-- Every checked law that is false for some small input, with that input. -/
def refuted (w : World) (only : String → Bool := fun _ => true) : List (String × String) :=
  w.fns.filterMap fun (k,e) => match e.state with
    | .done f => if f.law && k == f.key && only k then (refute w f).map fun xs =>
        (k,", ".intercalate ((f.names.zip xs).map fun (n,x) => s!"{n} = {w.print [] x}")) else none
    | _ => none

end Surface
