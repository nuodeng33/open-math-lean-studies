module
public import SecondPoleLinkPeakDirectionRequirements
public import SecondActualBoundaryDirect
public import NW226.Final
public import NW238.Final
public import NW252.Final

/-! Field obstructions in the order of the original inputs. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
open MultiplicationBudget.BReflection
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000

theorem true226 : Need226 := by
  exact from_wide (before:=TransferWide.System226.orig) (by decide +kernel) TransferWide.System226.sys226_reflection_tenth_complete_te0100w_unit_ideal

#print axioms true226

theorem true238 : Need238 := by
  exact from_wide (before:=TransferWide.System238.orig) (by decide +kernel) TransferWide.System238.sys238_reflection_tenth_complete_te0300w_unit_ideal

#print axioms true238

theorem true252 : Need252 := by
  exact from_wide (before:=TransferWide.System252.orig) (by decide +kernel) TransferWide.System252.sys252_reflection_tenth_complete_te0400w_unit_ideal

#print axioms true252

end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Pending
