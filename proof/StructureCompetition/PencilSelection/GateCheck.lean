module

public import StructureCompetition.PencilSelection.GateFilter

/-!
# Kernel evaluation of the degree test

SEVEN-FLAG.md §1. Reduction is checked in the kernel.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem gate_unique : gateFilter 7 [] = true := by decide +kernel

end
end StructureCompetition.PencilSelection
