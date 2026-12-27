import BReflection.OcticDirectT0Final
import BReflection.OcticDirectT1Final
import BReflection.OcticDirectT2Final
import BReflection.OcticDirectT3Final
import BReflection.OcticDirectT4Final
namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem q185_compact_all_directions_zero {K:Type} [CommRing K] (hp:(10007:K)=0) (x:ℕ→K)
    (h:∀ raw∈qDirectOrig,evalSPoly 11 x (unpackSPoly 512 raw)=0):
    ∀ i:Fin 5,octDirection x i.val=0:=by
  intro i
  fin_cases i
  · exact qDT0_zero hp x h
  · exact qDT1_zero hp x h
  · exact qDT2_zero hp x h
  · exact qDT3_zero hp x h
  · exact qDT4_zero hp x h
theorem q185_compact_direction_ideal:
    ∀ i:Fin 5,(MvPolynomial.X (octDirectionIndex i):MvPolynomial (Fin 11) (ZMod 10007))∈
      Ideal.span {g|∃ raw∈qDirectOrig,g=spolyToMvPoly 10007 11 (unpackSPoly 512 raw)} :=
  octic_direction_mem_of_zero qDirectOrig 512 q185_compact_all_directions_zero
#print axioms q185_compact_direction_ideal
end
end MultiplicationBudget.BReflection.OcticRank
