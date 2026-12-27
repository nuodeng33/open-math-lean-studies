import LeanChecker

/-!
Replay an ordered set of single-file Lean modules. Only imports from outside
the set are loaded into the starting kernel environment. A target reached
indirectly through an outside import is an error. Each target's declarations
are then submitted to Lean.Kernel.Environment.replay before any dependent
module is checked. The caller pins sources, objects and the ordered transcript.
-/
open Lean in
#eval show IO Unit from do
  let some targets ← IO.getEnv "BOOK_REPLAY_MODULES"
    | throw <| IO.userError "missing targets"
  let some paths ← IO.getEnv "BOOK_REPLAY_OLEANS"
    | throw <| IO.userError "missing locations"
  let names := targets.splitOn "|"
  let files := paths.splitOn "|"
  if names.length < 2 || names.length > 64 || names.length != files.length ||
      names.eraseDups.length != names.length then
    throw <| IO.userError "expected between two and sixty-four distinct targets and paths"
  let ids := names.map String.toName
  let mut external : Array Import := #[]
  let mut done : Array Name := #[]
  let mut inputs : Array ModuleData := #[]
  for target in names, path in files do
    let mod := target.toName
    if mod.isAnonymous || mod.toString != target then
      throw <| IO.userError "invalid module name"
    let actual ← IO.FS.realPath (← findOLean mod)
    unless actual == (← IO.FS.realPath ⟨path⟩) do
      throw <| IO.userError s!"unexpected object for {mod}"
    if (← (OLeanLevel.server.adjustFileName actual).pathExists) ||
        (← (OLeanLevel.private.adjustFileName actual).pathExists) then
      throw <| IO.userError s!"multipart module {mod}"
    let parts ← readModuleDataParts #[actual]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"missing module {mod}"
    if data.isModule || parts.size != 1 || data.constNames.size != data.constants.size then
      throw <| IO.userError s!"unexpected serialization for {mod}"
    for dep in data.imports do
      if ids.contains dep.module then
        unless done.contains dep.module do
          throw <| IO.userError s!"{mod} preceding {dep.module}"
      else if !external.contains dep then
        external := external.push dep
    inputs := inputs.push data
    done := done.push mod
  let (_, state) ← importModulesCore external |>.run
  let env ← finalizeImport state external {} 0 false false (isModule := true)
  for mod in ids do
    if env.header.moduleNames.contains mod then
      throw <| IO.userError s!"target already imported {mod}"
  let mut ctx := env.toKernelEnv
  for data in inputs, mod in ids do
    let mut add : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, c in data.constants do
      if n != c.name || add.contains n then
        throw <| IO.userError s!"invalid declaration table in {mod}"
      add := add.insert n c
    ctx ← ctx.replay add
    IO.println s!"replaying {mod}"
  env.freeRegions
