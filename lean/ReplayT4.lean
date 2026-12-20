import Lean.Replay

/-! Batch replay into an environment containing only the external
dependencies of the T4 modules. Run with run.py. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some file := args.head? | throw <| IO.userError "Missing plan"
  let entries := (← IO.FS.lines file).filter (· != "")
  let mut imports : Array Import := #[]
  let mut mods : Array Name := #[]
  for item in entries do
    if item.startsWith "+" then
      mods := mods.push (item.drop 1).toString.toName
    else
      imports := imports.push {module := item.toName}
  let base ← importModules imports {} 0
  let mut current := base.toKernelEnv
  let mut count := 0
  for m in mods do
    let file ← findOLean m
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let obj := level.adjustFileName file
      if ← obj.pathExists then files := files.push obj
    let parts ← readModuleDataParts files
    let some info := parts.back? | throw <| IO.userError s!"empty module: {m}"
    let mut items : Std.HashMap Name ConstantInfo := {}
    for n in info.1.constNames, ci in info.1.constants do
      if let .axiomInfo .. := ci then
        throw <| IO.userError s!"unexpected axiom: {n}"
      items := items.insert n ci
    current ← current.replay items
    count := count + items.size
    IO.println s!"kernel replay {m} {items.size}"
  IO.println s!"done {mods.size} modules, {count} entries"
