import LeanChecker

/- Execute the official import-based replay for exactly one named module.
   The caller pins the expected object path and checks the exit status
   and exact one-line success message. The target is never imported here. -/
open Lean in
#eval show IO Unit from do
  let some target ← IO.getEnv "BOOK_REPLAY_MODULE"
    | throw <| IO.userError "missing BOOK_REPLAY_MODULE"
  let some path ← IO.getEnv "BOOK_REPLAY_OLEAN"
    | throw <| IO.userError "missing BOOK_REPLAY_OLEAN"
  let mod := target.toName
  if mod.isAnonymous || mod.toString != target then
    throw <| IO.userError "invalid or noncanonical module name"
  let actual ← IO.FS.realPath (← findOLean mod)
  let requested ← IO.FS.realPath ⟨path⟩
  unless actual == requested do
    throw <| IO.userError s!"unexpected object for {mod}"
  replayFromImports mod
  IO.println s!"replaying {mod}"
