module

public import StructureCompetition.BinaryForms.EntropyWindow

/-! Exact rational margins for the large-degree entropy, concentration and curvature estimates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ}

theorem log_ten_small : log 10<2303/1000 := by
  rw [Real.log_ten_eq]
  linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]

theorem log_successor_small (hd : 10^6≤d) : log (d+1:ℝ)≤(1383/100)*d/10^6 := by
  have hh : (10:ℝ)^6≤d := by exact_mod_cast hd
  have hv := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<(d+1:ℝ)/10^6)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hv
  push_cast at hv
  linarith only [hh,hv,log_ten_small]

theorem log_half_pi : log (π/2)<1/2 := by
  have hh : (π/2)^2<exp 1 :=
    (pow_lt_pow_left₀ (show π/2<8/5 by linarith only [pi_lt_d2]) (by positivity)
      (by decide : 2≠0)).trans (by linarith only [Real.exp_one_gt_d9])
  have he := (Real.log_lt_iff_lt_exp (by positivity)).mpr hh
  rw [Real.log_pow] at he
  push_cast at he
  linarith only [he]

theorem log_concentration_margin (hd : 10^6≤d) :
    log (π/2)+log d+2*log (d+1:ℝ)<42*d/10^6 := by
  have hh : (10:ℝ)^6≤d := by exact_mod_cast hd
  have hv := Real.log_le_log (by positivity : 0<(d:ℝ)) (by linarith : (d:ℝ)≤d+1)
  linarith only [hh,hv,log_half_pi,log_successor_small hd]

theorem log_curvature_margin (hd : 10^6≤d) :
    log (192*(d+1:ℝ)^3)<47*d/10^6 := by
  have hh : (10:ℝ)^6≤d := by exact_mod_cast hd
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (192:ℝ)=2^6*3 by norm_num,Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  push_cast
  linarith only [hh,Real.log_two_lt_d9,Real.log_three_lt_d9,log_successor_small hd]

theorem small_entropy : binEntropy (1/200)<32/1000 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200/199)
  rw [entropy_expand,one_div (200:ℝ),Real.log_inv,show (1:ℝ)-(200:ℝ)⁻¹=(200/199:ℝ)⁻¹ by norm_num,
    Real.log_inv,show (200:ℝ)=2*10^2 by norm_num,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [hh,Real.log_two_lt_d9,log_ten_small]

end
end StructureCompetition.BinaryForms
