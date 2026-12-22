module

public import StructureCompetition.BinaryForms.SmallCheb

/-! Exact squared Bombieri norms along all rotated and signed low-degree Chebyshev families. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {a b : ℝ}

def normThree (s : ℝ) := s*((4*s-3)^2+3)

def normFour (s : ℝ) := (8*s^2-8*s+1)^2+(2-8*s)^2/6+1

def normFive (s : ℝ) := s*((16*s^2-20*s+5)^2+10*(1-2*s)^2+5)

theorem energy_three (ha : |a|=1) (hb : |b|≤1) (s : ℝ) :
    energy 3 (a • cheb 3 b s)=normThree (b^2) := by
  rw [cheb_rotation _ ha hb,cheb_three,normThree]
  simp only [energy_eq,coeff_add,coeff_C_mul_X_pow,coeff_C]
  norm_num [Finset.sum_range_succ,Nat.choose]
  ring

theorem energy_four (ha : |a|=1) (hb : |b|≤1) (s : ℝ) :
    energy 4 (a • cheb 4 b s)=normFour (b^2) := by
  rw [cheb_rotation _ ha hb,cheb_four,normFour]
  simp only [energy_eq,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X_pow]
  norm_num [Finset.sum_range_succ,Nat.choose]
  ring

theorem energy_five (ha : |a|=1) (hb : |b|≤1) (s : ℝ) :
    energy 5 (a • cheb 5 b s)=normFive (b^2) := by
  rw [cheb_rotation _ ha hb,cheb_five,normFive]
  simp only [energy_eq,coeff_add,coeff_C_mul_X_pow,coeff_C]
  norm_num [Finset.sum_range_succ,Nat.choose]
  ring

theorem normThree_deriv (s : ℝ) : HasDerivAt normThree (12*(2*s-1)^2) s := by
  have h := hasDerivAt_id' s
  convert h.mul (((((h.const_mul 4).sub_const 3).pow 2)).add_const 3) using 1
  · rfl
  simp only [Pi.pow_apply]
  norm_num
  ring

theorem normThree_strict : StrictMono normThree := by
  have he (s : ℝ) : normThree s=2+2*(2*s-1)^3 := by unfold normThree;ring
  intro x y h
  rw [he,he]
  exact add_lt_add_right (mul_lt_mul_of_pos_left ((show Odd 3 by decide).strictMono_pow
    (by linarith only [h] : 2*x-1<2*y-1)) (by norm_num)) _

end
end StructureCompetition.BinaryForms
