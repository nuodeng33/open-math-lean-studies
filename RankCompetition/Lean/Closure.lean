import Lean.Replay
import Lean.Util.FoldConsts
import Lean

/-!
Standalone replay of the proof dependency closure, starting with an
empty kernel. Invoked with lean --trust=0 --run. The ordinary module
checker in verify.py is kept as a separate check.
-/

open Lean

private def output (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def collect (src : Kernel.Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots ++ [``String.ofList, ``Char.ofNat, ``Quot, ``Quot.lift, ``Quot.ind, ``Quot.mk]
  while let name :: rest := todo do
    todo := rest
    if data.contains name then continue
    let some c := src.find? name | throw <| .userError s!"Missing declaration {name}"
    if c.isPartial || c.isUnsafe then
      throw <| .userError s!"Non-logical dependency {name}"
    if let .axiomInfo _ := c then
      unless #[`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| .userError s!"Additional axiom {name}"
    data := data.insert name c
    for dep in c.getUsedConstantsAsSet do
      if !data.contains dep then todo := dep :: todo
    if let .inductInfo ind := c then
      for dep in ind.all do
        if !data.contains dep then todo := dep :: todo
  return data

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := if args.isEmpty then [`RankCompetition] else args.map String.toName
  let env ← Lean.importModules (targets.map (fun n => {module := n})).toArray {} 0
  let src := env.toKernelEnv
  let mut roots : List Name := []
  let mut checked := 0
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`RankCompetition).isPrefixOf m do continue
    for n in data.constNames do
      let some c := src.find? n | throw <| .userError s!"Unknown declaration {n}"
      if c.isUnsafe || c.isPartial then
        if c.isTheorem then throw <| .userError s!"Invalid theorem {n}"
        continue
      if c.isTheorem then count := count+1
      roots := n :: roots
    checked := checked+1
    output s!"INPUT {m}"
  unless count > 0 do throw <| .userError "No theorems to replay"
  output s!"Collecting {roots.length} declarations including {count} theorems"
  let data ← collect src roots
  let quotTargets := #[`Quot.lift, `Quot.mk, `Quot.ind]
  let replayed := quotTargets.foldl (init:=data) (fun m k => m.erase k)
  let empty ← Lean.mkEmptyEnvironment 0
  output s!"Kernel replay of {data.size} declarations"
  let fresh ← empty.toKernelEnv.replay replayed
  for (name,original) in data.toList do
    let some actual := fresh.find? name | throw <| .userError s!"Not replayed {name}"
    unless actual.type == original.type && actual.levelParams == original.levelParams do
      throw <| .userError s!"Changed type {name}"
    if let .thmInfo th := original then
      let .thmInfo restored := actual | throw <| .userError s!"Not a theorem {name}"
      unless th.value == restored.value do throw <| .userError s!"Changed proof {name}"
    if quotTargets.contains name && actual != original then
      throw <| .userError s!"Changed quotient primitive {name}"
  output s!"PASS fresh replay {checked} modules, {count} theorems, {data.size} constants"
