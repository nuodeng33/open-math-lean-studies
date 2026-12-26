import Ch2SignedEndToEnd
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

#check @MultiplicationBudget.Ch2Signed3.signed_table
#check @MultiplicationBudget.Ch2Signed3.complex_count
#check @MultiplicationBudget.Ch2Signed3.complex_count_C
#check @MultiplicationBudget.Ch2Signed4.signed_table
#check @MultiplicationBudget.Ch2Signed4.complex_count
#check @MultiplicationBudget.Ch2Signed4.complex_count_C
#check @MultiplicationBudget.Ch2SignedEndToEnd.ch2_both_original_rational_samples

#print axioms MultiplicationBudget.Ch2Signed3.signed_table
#print axioms MultiplicationBudget.Ch2Signed3.complex_count
#print axioms MultiplicationBudget.Ch2Signed3.complex_count_C
#print axioms MultiplicationBudget.Ch2Signed4.signed_table
#print axioms MultiplicationBudget.Ch2Signed4.complex_count
#print axioms MultiplicationBudget.Ch2Signed4.complex_count_C
#print axioms MultiplicationBudget.Ch2SignedEndToEnd.ch2_both_original_rational_samples

run_cmd do
  let env ← getEnv
  let prefixes : Array Name := #[
    `AEndWinding, `AIndexGeometry, `AIndexGrid, `AQuadric, `AQuadricAxis,
    `AQuadricParam, `AQuadricResultant, `AQuadricTransfer, `ARealIndex,
    `ARealIndexFrame, `ARealIndexLocal, `AResultant, `AResultantGeneric,
    `AResultantGenericBase, `AResultantRegular, `AResultantSample
  ]
  let isLocalMod (m : Name) : Bool :=
    prefixes.any (·.isPrefixOf m) || m.toString.startsWith "Ch2Signed"
  let mut modCount : Nat := 0
  let mut ch2ModCount : Nat := 0
  let mut constCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut ch2ConstCount : Nat := 0
  let mut ch2ThmCount : Nat := 0
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless isLocalMod mod do continue
    modCount := modCount + 1
    let isCh2 := mod.toString.startsWith "Ch2Signed"
    if isCh2 then ch2ModCount := ch2ModCount + 1
    for info in data.constants do
      let name := info.name
      constCount := constCount + 1
      if info.isTheorem then thmCount := thmCount + 1
      if isCh2 then
        ch2ConstCount := ch2ConstCount + 1
        if info.isTheorem then ch2ThmCount := ch2ThmCount + 1
      let axs ← collectAxioms name
      unless axs.all (allowed.contains ·) do
        throwError "unexpected axioms in {mod} :: {name} -> {axs}"
  logInfo m!"ALL-CONSTANTS AUDIT PASS: {modCount} total local modules ({ch2ModCount} new Ch2Signed modules), {constCount} total constants ({thmCount} theorems; {ch2ConstCount} new Ch2Signed constants / {ch2ThmCount} new theorems), 0 unexpected axioms (strictly subset of [propext, Classical.choice, Quot.sound])"
