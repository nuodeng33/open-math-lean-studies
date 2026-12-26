module
public import FirstResidue177
public import NW177.Final
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Reduction.Case177
open MultiplicationBudget.BReflection.TransferWide.System177
set_option maxRecDepth 38000
theorem original_obstruction {K : Type} [CommRing K] [Algebra (ZMod 10007) K] (x : ℕ → K)
    (hrows : ∀ u∈orig.take 11, evalSPoly 11 x (unpackSPoly 2502 u)=0) :
    x 0=0 ∧ x 1=0 ∧ x 7=0 ∧ x 9=0 ∧ x 10=0 :=
  no_direction x hrows
     sys177_reflection_octic_rank_psq0_ideal_a
     sys177_reflection_octic_rank_psq0_ideal_f
     sys177_reflection_octic_rank_psq0_ideal_s
     sys177_reflection_octic_rank_psq0_ideal_n
     sys177_reflection_octic_rank_psq0_ideal_m
#print axioms original_obstruction
end MultiplicationBudget.BReflection.TransferWide.Reduction.Case177
