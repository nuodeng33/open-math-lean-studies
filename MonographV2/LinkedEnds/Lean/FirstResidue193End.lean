module
public import FirstResidue193
public import NW193.Final
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Reduction.Case193
open MultiplicationBudget.BReflection.TransferWide.System193
set_option maxRecDepth 38000
theorem original_obstruction {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ → K)
    (hrows : ∀ u∈orig.take 11, evalSPoly 11 x (unpackSPoly 2502 u)=0) :
    x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0 :=
  no_direction x hrows
     sys193_reflection_tenth_complete_affine_ideal_b
     sys193_reflection_tenth_complete_affine_ideal_w
     sys193_reflection_tenth_complete_affine_ideal_g
     sys193_reflection_tenth_complete_affine_ideal_r
#print axioms original_obstruction
end MultiplicationBudget.BReflection.TransferWide.Reduction.Case193
