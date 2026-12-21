import K96
open Yuta.K96

def takeOk (label : String) (x : Option α) : IO α :=
  match x with
  | some a => pure a
  | none => throw (IO.userError label)

def showCell : Cell → String
  | none => "未登録"
  | some b => toString b

def showPage (p : Page) := s!"[{showCell p.1}, {showCell p.2}]"

def describe : Request → String
  | .read k => s!"読取 key={k.toNat}"
  | .put k v _ => s!"書込 key={k.toNat} 値={v}"

def outcome : Outcome → String
  | none => "拒否"
  | some .written => "成功"
  | some (.found c) => showCell c

def transact (h : Handle l) (d : Disk) (r : Request) : IO Disk := do
  let (out,s) ← takeOk "access failed" (runRequest h d r).toOption
  IO.println s!"{describe r} → {outcome out}　保存領域={showPage s.bytes}　世代={s.epoch}　予約中={s.held}"
  return s

def main : IO Unit := do
  let old : Layout := ⟨false,false⟩
  let new : Layout := ⟨true,true⟩
  let a ← takeOk "old store" (engine old)
  let b ← takeOk "new store" (engine new)
  let m ← takeOk "migration" (adapter old new)
  let d : Disk := ⟨7,42,8,old,(none,none),[97]⟩
  let h := Handle.mk d.lease a
  let d ← transact h d (.read false)
  let d ← transact h d (.put false true false)
  let d ← transact h d (.put false true true)
  let (fresh,d) ← takeOk "switch" (switchTo h d m b).toOption
  IO.println s!"移行完了　保存領域={showPage d.bytes}　世代={d.epoch}"
  match runRequest h d (.read false) with
  | .error (.unavailable (.stale _)) => IO.println "旧ハンドルを拒否（世代が不一致）"
  | _ => throw (IO.userError "stale handle test failed")
  let d ← transact fresh d (.read false)
  let _ ← transact fresh d (.read true)
