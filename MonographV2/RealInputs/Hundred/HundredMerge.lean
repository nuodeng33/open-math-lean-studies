import HundredOriginalSumLevels

/-! The merge uses the smaller of the two input pools in the atom estimates.
At the printed scale both formulas for the candidate threshold equal L^(-1/12). -/
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real ActivationBudget CutRanks Variations Specialization
noncomputable section
set_option maxHeartbeats 1200000

theorem theta_at_merge (κ L w : ℝ) (j : ℕ) (hk : 0 < κ) (hw : κ ≤ w)
    (hL : 0 < L) (hlog : (2:ℝ)^22 ≤ logTwo L) (hj : L ≤ (2:ℝ)^j) :
    thetaLevel κ L w j = L ^ (-1/12:ℝ) := by
  let u := logTwo L
  have hu : (2:ℝ)^22 ≤ u := hlog
  have hel : L = (2:ℝ)^u := by
    unfold u logTwo
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.exp_log hL]
  have hju : u ≤ (j:ℝ) := by
    rw [hel,← Real.rpow_natCast (2:ℝ)] at hj
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp hj
  have hsmall : u^4 ≤ (2:ℝ)^(u/3) := by
    calc
      u^4 = (2:ℝ)^8 * (u/4)^4 := by ring
      _ ≤ (2:ℝ)^8 * (2:ℝ)^(u/4) := mul_le_mul_of_nonneg_left
        (pow4_le_two_rpow_large (u/4) (by linarith only [hu])) (by norm_num)
      _ = (2:ℝ)^(((8:ℕ):ℝ) + u/4) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by push_cast; linarith only [hu])
  unfold thetaLevel
  apply max_eq_left
  change u^4 * (2:ℝ)^(-(j:ℝ)/2) * (κ/w) ≤ _
  calc
    _ ≤ (2:ℝ)^(u/3) * (2:ℝ)^(-(j:ℝ)/2) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsmall (by positivity))
        ((div_le_one (hk.trans_le hw)).mpr hw) (div_nonneg hk.le (hk.le.trans hw)) (by positivity)
    _ = (2:ℝ)^(u/3 + -(j:ℝ)/2) := by
      rw [mul_one,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    _ ≤ (2:ℝ)^(u*(-1/12)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hju,hu])
    _ = L^(-1/12:ℝ) := by rw [hel,Real.rpow_mul (by norm_num : (0:ℝ)≤2)]

variable {K : Type} [Field K] [CharZero K] {P : Route K} {n p_cut : ℕ} {s : ℝ}

theorem exact_threshold_100 (sched : OriginalPrepSchedule P n p_cut s)
    (κ : ℝ) (hk : 0 < κ) (hs : 0 < s)
    (p : ℕ) (hp : p ∈ Icc 1 sched.g) (j : ℕ) (hj : j ∈ Icc 1 (prepLevels sched.d p)) :
    thetaLevel κ (sched.L p) (canonWold κ sched.L sched.d p j) j =
      thetaLevel κ (sched.L p) (if j ≤ 1 then sched.L p * κ / 2
        else (poolSize κ (sched.L p) (j-1) : ℝ)) j := by
  by_cases h1 : j ≤ 1
  · simp [canonWold,h1]
  by_cases hd : j ≤ sched.d p
  · simp [canonWold,h1,hd]
  have last := (mem_Icc.mp hj).2
  have hp1 : ¬ p ≤ 1 := by
    intro h
    simp only [prepLevels,ite_eq_left h] at last
    omega
  have one (i : ℕ) (hi : i∈Icc 1 sched.g) (k : ℕ) : κ ≤ (poolSize κ (sched.L i) k:ℝ) := by
    have hli : 1 ≤ sched.L i := (show (1:ℝ) ≤ 2^100 by norm_num).trans
      (orig_sched_L_ge_pow100 sched hs i hi)
    refine le_trans ?_ (poolSize_ge κ (sched.L i) k)
    exact le_mul_of_one_le_right hk.le (Real.one_le_rpow hli (by positivity))
  have hp0 : p-1∈Icc 1 sched.g := by
    have he := mem_Icc.mp hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hL := orig_sched_L_pos sched hs p hp
  have hlog := sched.hL_log p hp
  have hl : sched.L p ≤ (2:ℝ)^j := by
    have high := (canonD_specs (sched.L p) (orig_sched_L_ge_pow100 sched hs p hp)).2.1
    rw [←sched.hd_eq p hp] at high
    push_cast at high
    rw [show (65536 : ℝ) = 2^16 by norm_num] at high
    have mn : (1:ℝ) ≤ logTwo (sched.L p) := (show (1:ℝ) ≤ 2^22 by norm_num).trans hlog
    have cmp : (2:ℝ)^16 * sched.L p ≤ (2:ℝ)^71 * sched.L p * logTwo (sched.L p) :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)^16 ≤ 2^71) hL.le).trans
        (le_mul_of_one_le_right (by positivity) mn)
    have ub : sched.L p ≤ (2:ℝ)^(sched.d p) :=
      (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2^16)).mp (cmp.trans high)
    exact ub.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hw : κ ≤ canonWold κ sched.L sched.d p j := by
    simp only [canonWold,ite_eq_right h1,ite_eq_right hd,ite_eq_right hp1]
    exact le_min (one p hp _) (one _ hp0 _)
  rw [ite_eq_right h1,theta_at_merge κ _ _ j hk hw hL hlog hl,
      theta_at_merge κ _ _ j hk (one p hp (j-1)) hL hlog hl]

#print axioms theta_at_merge
#print axioms exact_threshold_100
end
end MultiplicationBudget.RollingFourier.Printed100
