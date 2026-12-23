import research.B51.Check
namespace B51
inductive Value where
  | skip
  | closure (body : Code) (env : List Value)
  | pair (x y : Value)
  | base (k : Key)
  | node (k : Key) (a l r : Value)
  deriving Repr

-- Erased positions keep a slot, but never get the logical child.
mutual
def run : Nat → List Value → Code → E Value
  | 0,_,_ => .error "fuel"
  | n+1,g,c => do
    match c with
    | .var i => match g[i]? with
      | some v => return v
      | none => throw "scope"
    | .skip => return .skip
    | .lam b => return .closure b g
    | .app f x => call n (← run n g f) (← run n g x)
    | .pair x y => return .pair (← run n g x) (← run n g y)
    | .split t b =>
      let .pair x y ← run n g t | throw "pair"
      run n (y::x::g) b
    | .base k => return .base k
    | .node k a l r => return .node k (← run n g a) (← run n g l) (← run n g r)
    | .fold k z s x => visit n k (← run n g z) (← run n g s) (← run n g x)
def call : Nat → Value → Value → E Value
  | n+1,.closure b g,x => run n (x::g) b
  | _,_,_ => .error "call or fuel"
def visit : Nat → Key → Value → Value → Value → E Value
  | _+1,k,z,_,.base j => if j = k then .ok z else .error "base family"
  | n+1,k,z,s,.node j a l r => do
    unless j = k do throw "node family"
    let left ← visit n k z s l
    match k.shape with
    | .unit => throw "unit"
    | .unary => call n (← call n s .skip) left
    | .chain => call n (← call n (← call n s a) .skip) left
    | .binary =>
      let right ← visit n k z s r
      let h ← call n (← call n (← call n s a) .skip) .skip
      call n (← call n h left) right
  | _,_,_,_,_ => .error "bad fold or fuel"
end

-- Only inspect first-order data, never compare closure representations.
def quoteData : Value → E (Term 0)
  | .base k => .ok (.base k)
  | .pair x y => do return .pack (.univ 0) (← quoteData x) (← quoteData y)
  | .node k a l r => do
    let x ← if k.shape == .unary then pure (.base k) else quoteData a
    let y ← if k.shape == .binary then quoteData r else pure (.base k)
    return .node k x (← quoteData l) y
  | _ => .error "not first-order data"
end B51
