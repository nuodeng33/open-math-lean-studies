module

public import StructureCompetition.SignedGluing.ScaledExample

/-!
# The exact limiting polynomial expansions

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. The two terms below
row seven in the lower polynomial remain arbitrary in this computation.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem base_upper_expansion : C (16:ℝ)*exampleF 0 0 0 =
    C 16*X^24+C 32*X^22+C 32*X^21+C 16*X^20+C 48*X^19+C 16*X^18+C 16*X^17
      +C 20*X^16+C 12*X^14+C 8*X^13+C 4*X^12+C 12*X^11+C 8*X^10-C 8*X^9+C 8*X^8
      -C 8*X^7-C 15*X^6+C 6*X^5-C 6*X^4-C 8*X^3 := by
  rw [upper_exact,mul_add,upper_scaled,Prefix.T,example_L,show (examplePrefix 0).H = baseH from rfl]
  calc
    _ = 4*(2*baseH)^2*X^8 + (2*baseH)^2 + 2*(2*baseH)*X^2 -
        6*(2*baseH)*X-4*X^6+4*X^5-8*X^3 := by
      rw [map_ofNat]
      ring
    _ = _ := by rw [twice_base,twiceH];simp only [map_ofNat];ring

theorem base_lower_expansion (l m : ℝ) : C (4:ℝ)*exampleG 0 0 l m =
    C 4*X^20+C 8*X^18+C 8*X^17+C 4*X^16+C 12*X^15+C 8*X^14+C 8*X^12-C 3*X^10
      +C 2*X^9-C 2*X^8-C l*X^6-C l*X^5-C m*X^3 := by
  rw [lower_exact,mul_add,lower_scaled,Prefix.T,example_L,show (examplePrefix 0).H = baseH from rfl]
  calc
    _ = (2*baseH)^2*X^4 + 2*(2*baseH)*X^6-2*(2*baseH)*X^5-
        C l*X^6-C l*X^5-C m*X^3 := by
      rw [map_ofNat]
      ring
    _ = _ := by rw [twice_base,twiceH];simp only [map_ofNat];ring

end
end StructureCompetition.SignedGluing
