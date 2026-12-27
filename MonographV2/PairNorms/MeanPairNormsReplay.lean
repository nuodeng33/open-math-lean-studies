import LeanChecker

open Lean in
#eval show IO Unit from do
  let target := "MeanPairNorms"
  let mod := target.toName
  let actual ← IO.FS.realPath (← findOLean mod)
  let requested ← IO.FS.realPath ⟨target ++ ".olean"⟩
  unless actual == requested do
    throw <| IO.userError s!"unexpected object for {mod}"
  replayFromImports mod
  IO.println s!"replaying {mod}"
