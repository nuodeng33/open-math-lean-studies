module
public import NW019T.Prepare
public import FirstSliceResult019
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019
theorem sys019_reflection_balanced_complete_main_unit_ideal :
    (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span
    {g | ∃ t ∈ ReviewCut.orig, g = spolyToMvPoly 31 10 (unpackSPoly 2502 t)} := by
  rw [ReviewCut.inputs_equal]
  exact Enlarged.Dictionary.cut_unit_ideal
#print axioms sys019_reflection_balanced_complete_main_unit_ideal
end MultiplicationBudget.BReflection.TransferWide.System019
