import GramCombined
import TurnReal
import WindowWord
import Lean

open Lean

def proofChain (env : Environment) (src dst : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut todo := #[[src]]
  let mut pos := 0
  while pos < todo.size do
    let path := todo[pos]!
    pos := pos + 1
    let name := path.head!
    if name == dst then
      IO.println (String.intercalate " -> " (path.reverse.map (·.toString)))
      return
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    let .thmInfo _ := info | continue
    let some value := info.value? true | continue
    for n in value.getUsedConstants do
      if ["SpectralMenu.", "OrderWindow.", "TraceCost.", "BoundaryGram.",
          "SupportChoice.", "StructureCompetition.", "Reselection.", "PoleSequence.",
          "LetterCost.","AffineLift.","LogRank."].any (fun pre => n.toString.startsWith pre)
         && !seen.contains n then
        todo := todo.push (n :: path)
  throw (IO.userError s!"missing proof path {src} -> {dst}")

#eval show CoreM Unit from do
  let env ← getEnv
  proofChain env ``BoundaryGram.covers_window ``OrderWindow.shifted_injective
  proofChain env ``BoundaryGram.covers_window ``TraceCost.Data.boundary
  proofChain env ``BoundaryGram.necessary ``OrderWindow.shifted_injective
  proofChain env ``TraceCost.Input.bounds ``OrderWindow.shifted_injective
  proofChain env ``TraceCost.Input.bounds ``TraceCost.numerator_value
  proofChain env ``TraceCost.Input.boundary_formula ``TraceCost.Data.boundary
  proofChain env ``SpectralMenu.batch_score ``OrderWindow.shifted_injective
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.Block.root_eq
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.Block.unique
  proofChain env ``SpectralMenu.batch_score ``StructureCompetition.theorem1_simultaneous_minimum
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.menu_exact
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.batch_iff
  proofChain env ``SpectralMenu.true_minimum ``OrderWindow.shifted_injective
  proofChain env ``OrderWindow.Word.recover_F ``OrderWindow.shifted_injective
  proofChain env ``SpectralMenu.price_cover ``OrderWindow.shifted_injective
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.compulsory
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.sufficient
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.Block.tail
  proofChain env ``SpectralMenu.batch_score ``SpectralMenu.Block.expansion
