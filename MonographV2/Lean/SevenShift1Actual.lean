import SevenRadiiRounding
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000
/-- The odd-row linear coefficient in the original shift bound is rounded
up separately, before multiplication by the upper k-grid endpoint index. -/
theorem shift1_upper (n m j : ℕ) :
    (if j%2=0 then 0 else
      (Nat.choose 19 (j/2):ℝ)*((m:ℝ)/qd)^(e j-1)*((A:ℝ)*n/B)/2880)
      ≤ scaleNat U (shift1 n m j) := by
  by_cases hj : j%2=0
  · simp [shift1,hj,scaleNat]
  · simp only [shift1,hj,ite_false]
    let numerator : ℕ := U*Nat.choose 19 (j/2)*m^(e j-1)*(A*n)
    let denominator : ℕ := qd^(e j-1)*B*2880
    have hd : 0<denominator := by
      unfold denominator
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    have h := div_le_div_of_nonneg_right (ceil_div_upper numerator denominator hd) (Nat.cast_nonneg U)
    apply le_trans _ h
    apply le_of_eq
    dsimp [numerator,denominator]
    push_cast
    simp only [div_pow]
    have hU : (U:ℝ)≠0 := by norm_num [U]
    have hqd : (qd:ℝ)≠0 := by norm_num [qd]
    have hB : (B:ℝ)≠0 := by norm_num [B]
    field_simp
#print axioms shift1_upper
end
end ChapterSixVolume
