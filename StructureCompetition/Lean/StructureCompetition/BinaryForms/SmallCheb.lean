module

public import StructureCompetition.BinaryForms.RealWeights

/-! The homogeneous Chebyshev coefficients in degrees three, four and five. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a b : ℝ}

theorem cheb_rotation (d : ℕ) (ha : |a|=1) (hb : |b|≤1) (s : ℝ) :
    energy d (a • cheb d b s)=energy d (cheb d b 0) := by
  have hm : Motion d a (-s) 1 (cheb d b 0) (a • cheb d b s) := by
    intro t
    rw [trace_scale,cheb_trace _ hb,cheb_trace _ hb,sub_zero,one_mul,sub_eq_add_neg]
  exact hm.pairing hm ha abs_one (cheb_form _ _ _) ((cheb_form _ _ _).scale _)

theorem cheb_three (b : ℝ) : cheb 3 b 0=C (b*(4*b^2-3))+C (-3*b)*X^2 := by
  simp only [cheb,axis,atom,lin,sin_zero,cos_zero,map_zero,map_one,mul_zero,zero_add,
    smul_eq_C_mul,radial,pow_one,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  ring

theorem cheb_four (b : ℝ) :
    cheb 4 b 0=C (8*b^4-8*b^2+1)+C (2-8*b^2)*X^2+X^4 := by
  simp only [cheb,axis,atom,lin,sin_zero,cos_zero,map_zero,map_one,mul_zero,zero_add,
    smul_eq_C_mul,radial,pow_one,map_mul,map_sub,map_add,map_pow,map_ofNat]
  ring

theorem cheb_five (b : ℝ) :
    cheb 5 b 0=C (b*(16*b^4-20*b^2+5))+C (10*b*(1-2*b^2))*X^2+C (5*b)*X^4 := by
  simp only [cheb,axis,atom,lin,sin_zero,cos_zero,map_zero,map_one,mul_zero,zero_add,
    smul_eq_C_mul,radial,pow_one,map_mul,map_sub,map_add,map_pow,map_ofNat]
  ring

end
end StructureCompetition.BinaryForms
