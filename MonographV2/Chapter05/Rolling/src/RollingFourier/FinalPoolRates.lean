module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Explicit eventual conversion of the original self-convolution
bound 2(1.01)^j/(LK) into 1/(K L^.9). The depth bound j≤3 log₂ L
and L≥2^20 are more than sufficient. -/
theorem final_self_convolution_rate (L K : ℝ) (j : ℕ) (hL : (2:ℝ)^20 ≤ L)
    (hK : 0 < K) (hj : (j:ℝ) ≤ 3*(Real.log L/Real.log 2)) :
    2*(1.01:ℝ)^j/(L*K) ≤ 1/(K*L^(9/10:ℝ)) := by
  have hLp : 0 < L := (by positivity : 0 < (2:ℝ)^20).trans_le hL
  have hpow : (1.01:ℝ) ≤ (2:ℝ)^(1/64:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 64) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hg : (1.01:ℝ)^j ≤ L^(3/64:ℝ) := by
    calc
      _ ≤ ((2:ℝ)^(1/64:ℝ))^j := pow_le_pow_left₀ (by norm_num) hpow _
      _ = (2:ℝ)^((j:ℝ)/64) := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ (2:ℝ)^(3*(Real.log L/Real.log 2)/64) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = L^(3/64:ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.rpow_def_of_pos hLp]
        congr 1
        field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hmargin : 2 ≤ L^(17/320:ℝ) := by
    calc
      _ ≤ (2:ℝ)^(17/16:ℝ) := by
        nth_rw 1 [← Real.rpow_one (2:ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2:ℝ)^20)^(17/320:ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have htotal : 2*(1.01:ℝ)^j ≤ L^(1/10:ℝ) := by
    calc
      _ ≤ 2*L^(3/64:ℝ) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ ≤ L^(17/320:ℝ)*L^(3/64:ℝ) :=
        mul_le_mul_of_nonneg_right hmargin (by positivity)
      _ = _ := by rw [← Real.rpow_add hLp]; norm_num
  calc
    _ ≤ L^(1/10:ℝ)/(L*K) := div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := by
      have hp : L^(9/10:ℝ)*L^(1/10:ℝ) = L := by rw [← Real.rpow_add hLp]; norm_num
      field_simp
      nlinarith

/-- Explicit small-set mass consequence of W/K growing: the occupancy
bound 16(|S|+ceil K/L²)/W is ≤10^-3 for |S|≤ceil 128K, K≥1,L≥1,
and W≥2^22 K. The retained law can then be passed to TerminalTree.light. -/
theorem final_small_set_rate (K L W b d : ℝ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hW : (2:ℝ)^22*K ≤ W)
    (hb : b ≤ 128*K+1) (hd : d ≤ K/L^2+1) :
    16*(b+d)/W ≤ (0.001:ℝ) := by
  have hK0 : 0 < K := by linarith
  have hW0 : 0 < W := (by positivity : 0 < (2:ℝ)^22*K).trans_le hW
  have hL0 : 0 < L := by linarith
  have hKL : K/L^2 ≤ K := (div_le_iff₀ (sq_pos_of_pos hL0)).2
    (by have hsq : 1 ≤ L^2 := one_le_pow₀ hL; exact le_mul_of_one_le_right hK0.le hsq)
  apply (div_le_iff₀ hW0).2
  norm_num at hW ⊢
  linarith

end
end MultiplicationBudget.RollingFourier
