import LeanChecker

/- Replay a small list of modules sequentially through Lean's official
   checker. The caller checks the exact ordered lines and exit status.
   Every target is resolved independently, without importing it here. -/
open Lean in
#eval show IO Unit from do
  let some targets ← IO.getEnv "BOOK_REPLAY_MODULES"
    | throw <| IO.userError "missing BOOK_REPLAY_MODULES"
  let some files ← IO.getEnv "BOOK_REPLAY_OLEANS"
    | throw <| IO.userError "missing BOOK_REPLAY_OLEANS"
  let names := targets.splitOn "|"
  let paths := files.splitOn "|"
  if names.length < 2 || names.length > 4 || names.length != paths.length ||
      names.eraseDups.length != names.length then
    throw <| IO.userError "expected two to four distinct targets and their paths"
  for target in names, path in paths do
    let mod := target.toName
    if mod.isAnonymous || mod.toString != target then
      throw <| IO.userError "invalid or noncanonical module name"
    let actual ← IO.FS.realPath (← findOLean mod)
    let requested ← IO.FS.realPath ⟨path⟩
    unless actual == requested do
      throw <| IO.userError s!"unexpected object for {mod}"
    replayFromImports mod
    IO.println s!"replaying {mod}"
