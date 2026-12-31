import research.Right.Check15
import Tests.SourceMeaning

namespace Right.Probe16
open Surface Reread Check15

def describe (label : String) (ms : List Surface.Spec) (expect := true) : IO Unit := do
  let b ← IO.ofExcept (Surface.build ms)
  let full ← IO.ofExcept (b.core.written ms)
  let w := b.core
  let t ← IO.monoMsNow
  let ok := (everything ms b).isOk
  unless ok == expect do throw (IO.userError s!"unexpected acceptance for {label}: {ok}")
  let t' ← IO.monoMsNow
  let names := (fnNames full).all fun x => x != "refl" && !isUpper x
  let args := full.all fun m => m.items.all fun | .fn d => !d.params.any (·.name == "refl") | _ => true
  let keys := w.fns.all fun (k,e) => match e.state with | .done f => f.key == k | _ => true
  let defs := running w
  let defined := full.all fun m => m.items.all fun
    | .fn d =>
      let k := m.name ++ "." ++ d.name
      d.law || d.body.isNone || w.fns.all fun (x,e) => !(e.state matches .done _) ||
        !(x == k || x.startsWith (k ++ "[")) || (defs.lookup x).isSome
    | _ => true
  let src := Placing.sources full (wholeOf full w)
  let lookup := full.all fun m => (fnNames full).all fun x =>
    let v := actualView full w m [] false ""
    match ownerOf v x, Meaning.body src m.name x with
    | some (o,d), some (h,g) => baseOf v o d == h ++ "." ++ g.name
    | _,_ => true
  let ground := (context? full w).isSome
  let t'' ← IO.monoMsNow
  IO.println s!"{label}: owed={b.holes.length} parts={b.substitutions.length} whole={w.env.kernel.module.items.all (·.body.isSome)} read={ok} {t'-t}ms, names/params/keys/defined/lookup/ground={[names,args,keys,defined,lookup,ground]} {t''-t'}ms"
  (← IO.getStdout).flush

def run : IO Unit := do
  let ms ← IO.ofExcept (parse "input" "Spec M { data N { Z; S; } fn f(n: N): N { Z } }")
  for (name,arg) in [("f","n"),("refl","n"),("F","n"),("f","refl"),("f","F"),("$0","n"),("f","$0")] do
    describe s!"{name}({arg})" (ms.map fun m => {m with items := m.items.map fun
      | .fn d => .fn {d with name, params := d.params.map fun p => .mk p.pos p.usage arg p.ty}
      | i => i}) (name != "refl" && name != "F")
  for text in ["Spec A { data N { Z; } fn f: N; fn g: N { f } }",
      "Spec A { data N; fn id(n: N): N { n } }",
      "Spec M { data N { Z; S; } fn f(n: N): N { n } fn g(n: N): N { f(n) } }"] do
    describe text (← IO.ofExcept (parse "input" text))
  for ps in [["Lex"],["Indexed"],["Nest"],["Compiler"],["Box/Spec","Box/Twice","Box/Client"],
      ["Queue/Spec","Queue/Chain","Queue/Client"]] do
    describe (toString ps) (← Tests.SourceMeaning.read ps)
end Right.Probe16

#eval Right.Probe16.run
