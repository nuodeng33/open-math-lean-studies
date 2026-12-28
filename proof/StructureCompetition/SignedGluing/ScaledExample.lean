module

public import StructureCompetition.SignedGluing.ExampleWeak

/-!
# Clearing the fixed power-of-two denominators

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Both limiting pairs
use the same octic, the same first polynomial and the same high rows
of the twenty.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def baseH := (examplePrefix 0).H
def twiceH : ℝ[X] := 2*X^8+2*X^6+2*X^5+X^3

theorem example_L (e : ℝ) : (examplePrefix e).L = X^4 := by
  simp [Prefix.L,examplePrefix,quartic]

theorem twice_base : 2*baseH = twiceH := by
  have h : (2:ℝ[X])*C (1/2:ℝ) = 1 := by rw [← map_ofNat C,← map_mul];norm_num
  simp only [baseH,examplePrefix,Prefix.H,twiceH,add_zero,map_one,map_zero,zero_mul,one_mul]
  linear_combination X^3 * h

theorem upper_scaled :
    C (16:ℝ)*(examplePrefix 0).rows (upperRows 0 0) =
      4*baseH^2+4*baseH*X^2-12*baseH*X-4*X^6+4*X^5-8*X^3 := by
  simp only [baseH,Prefix.rows,upperRows,Prefix.low,example_L,mul_add,← mul_assoc,← map_mul]
  norm_num [map_ofNat]
  ring

theorem lower_scaled (l m : ℝ) :
    C (4:ℝ)*(examplePrefix 0).rows (lowerRows 0 l m) =
      -(C l*X^6)-C l*X^5-C m*X^3 := by
  have h (a : ℝ) : 4*(-a/4) = -a := by ring
  simp only [Prefix.rows,lowerRows,Prefix.low,example_L,mul_add,← mul_assoc,← map_mul]
  simp only [h,map_neg,neg_zero,zero_div,mul_zero,map_zero,zero_mul]
  ring

end
end StructureCompetition.SignedGluing
