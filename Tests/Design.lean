import Yuta.Surface.DesignTerms

namespace Tests.Design
open Surface Surface.Recheck Surface.Recheck.Minimal Surface.Recheck.Design

private def source := "Spec S { data B { L; H; } fn f: B { H } fn g: B { H }
 fn either: B { match f { L => g; H => H; } }
 fn indirect(b: B): B { f }
 fn client: B { indirect(g) }
 fn bind: B { let arg0 = g; match g { L => f; H => arg0; } }
}"

private def ans (k : String) (args : List String := []) :=
  Premise.answer ⟨"S." ++ k,args⟩

private def properties : Err Bool := do
  let a ← edit [] [("s",source)]
  let ⟨_,d⟩ ← infer a.2 "S.either"
  let c ← d.certificate
  unless d.samples.length == 9 && c.plans.length == 4 &&
    c.plans.contains [.definition "S.g"] && c.plans.contains [ans "g"] do return false
  -- The first generated argument and a local variable are both called arg0.
  let ⟨_,shadow⟩ ← infer a.2 "S.bind"
  unless shadow.projection.isSome && shadow.samples.length == 9 do return false
  -- g's text can stay the same while f changes its answer.
  let b ← edit [] [("s",source.replace "fn g: B { H }" "fn g: B { f }")]
  let ⟨q,d'⟩ ← infer b.2 "S.either"
  let plans := boundaries q d'.samples
  unless plans.length == 3 && plans.contains [ans "g"] && !plans.contains [.definition "S.g"]
    do return false
  let some w := witness q d'.samples [ans "g"] (ans "g") | return false
  unless !w.passes q && !w.holds (ans "g") do return false
  unless d'.samples.any (fun s => s.holds (.definition "S.g") &&
    !s.holds (ans "g") && !s.passes q) do return false
  -- An indirect read of f is invisible in the lifted body. The validator
  -- must reject the transformation instead of certifying a constant.
  match infer a.2 "S.client" with
  | .ok _ => return false
  | .error msg => unless msg.contains "abstraction changes S.client" do throw msg
  -- Independently check the real edits. Pointwise calls can be premises.
  let r : Request := ⟨[ans "indirect" ["L"],ans "g"],[ans "client"]⟩
  let direct ← study a.2 ["S.f","S.g"] r
  unless (← direct.certificate).plans == [[ans "indirect" ["L"]]] do return false
  -- An insufficient vocabulary and an empty sufficient set are different.
  let missing ← study a.2 ["S.f"] ⟨[],[ans "client"]⟩
  let trivial ← study a.2 [] ⟨[],[ans "client"]⟩
  unless (← missing.certificate).plans == [] && (← trivial.certificate).plans == [[]] do return false
  -- Arbitrary combinations of definition and observation goals.
  let pair := [.definition "S.g", ans "client"]
  let query : Request := ⟨[.definition "S.g",ans "f",ans "f"],pair⟩
  let two ← study a.2 ["S.f","S.g"] query
  unless boundaries query two.samples ==
    [[.definition "S.g",ans "f"]] do return false
  return !(study a.2 ["S.f"] ⟨[],[ans "missing"]⟩).isOk

#guard properties.toOption == some true

private def src := "Spec S { data B { L; H; } data T { Red; Green; Blue; }
 fn either(f: B,g: B): B { match f { L => g; H => H; } }
 fn both(f: B,g: B): B { match f { L => L; H => g; } }
 fn mixed(f: B,g: B,h: B): B { either(f,both(g,h)) }
 fn fixed(f: B,g: B): B { H }
 fn switch(t: T,b: B): B { match t { Red => H; Green => b; Blue => L; } }
}"

private def directTerms : Err Bool := do
  let a ← edit [] [("s",src)]
  let cases := [("either",["H","H"],[[1],[0]]),("either",["L","L"],[[0,1]]),
    ("both",["H","H"],[[0,1]]),("mixed",["H","H","H"],[[1,2],[0]]),
    ("fixed",["L","L"],[[]]),("switch",["Red","L"],[[0]]),("switch",["Green","H"],[[0,1]])]
  for (k,b,expected) in cases do
    let c ← buildPlans a.2 ("S." ++ k) b
    unless c.plans == expected do return false
    if k == "either" && b == ["H","H"] then
      for wrong in ["Mask(Skip, Skip)","Mask(Keep, Keep)"] do
        let text := c.source.replace "Mask(Skip, Keep)" wrong
        let generated ← parse "tampered" text
        if text == c.source || (certify build (a.1 ++ generated)).isOk then return false
  return !(buildPlans a.2 "S.switch" ["Red","Blue"]).isOk

#guard directTerms.toOption == some true

-- Red and Green give different answers to color but the same answer
-- to visible. The property distinguishes precisely the relevant changes.
private def coarser : Err Bool := do
  let a ← edit [] [("s","Spec S { data T { Red; Green; Blue; } data B { L; H; }
    fn color: T { Red }
    fn visible: B { match color { Red => H; Green => H; Blue => L; } }
    fn render: B { visible } }")]
  let q : Request := ⟨[ans "visible"],[ans "render"]⟩
  let d ← study a.2 ["S.color"] q
  let some green := d.samples.find? (·.edit == [("S.color",some "Green")]) | return false
  let some bad := witness q d.samples [ans "visible"] (ans "visible") | return false
  return green.passes q && green.holds (ans "visible") &&
    bad.edit == [("S.color",some "Blue")] && (← d.certificate).plans == [[ans "visible"]]

#guard coarser.toOption == some true

-- All binary Boolean operations at all reference inputs. The independent
-- oracle checks constant rows and columns, without subset enumeration.
#eval show IO Unit from do
  let bits := ["L","H"]
  for a in bits do
    for b in bits do
      for c in bits do
        for d in bits do
          let code := "Spec S { data B { L; H; } fn op(x: B,y: B): B { match x {
            L => match y { L => " ++ a ++ "; H => " ++ b ++ "; };
            H => match y { L => " ++ c ++ "; H => " ++ d ++ "; }; } } }"
          let s ← IO.ofExcept (edit [] [("s",code)])
          for x in bits do
            for y in bits do
              let row := if x == "L" then a == b else c == d
              let col := if y == "L" then a == c else b == d
              let want := if a == b && a == c && a == d then [[]]
                else if row && col then [[1],[0]] else if row then [[0]]
                else if col then [[1]] else [[0,1]]
              let result ← IO.ofExcept (buildPlans s.2 "S.op" [x,y])
              unless result.plans == want do
                throw (IO.userError (reprStr (a,b,c,d,x,y,result.plans,want)))

#print axioms restore_introduce
#print axioms introduce_injective
#print axioms restore_body
#print axioms edits_iff
#print axioms Study.faithful
#print axioms Study.minimal_iff
#print axioms Study.necessary
#print axioms witness_exists

end Tests.Design
