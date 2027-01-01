module

public import LogRank.GraftShort

/-! Evaluate the transpose on product vectors, uniformly in the second input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {K : ℝ} {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}
  {Q : Matrix Z (H × L) ℝ}

theorem arm_sub (S : Y → Matrix H (Fin m) ℝ) (c d : Fin m → ℝ) :
    arm S (c-d) = arm S c - arm S d := by
  ext a i
  simp only [arm,of_apply,mulVec_sub,Matrix.sub_apply,Pi.sub_apply,mul_sub]

theorem arm_smul (S : Y → Matrix H (Fin m) ℝ) (r : ℝ) (c : Fin m → ℝ) :
    arm S (r • c) = r • arm S c := by
  ext a i
  simp only [arm,of_apply,mulVec_smul,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem arm_homogeneous {x : H → ℝ} {C : ℝ}
    (hx : ∀ c, c ⬝ᵥ c = 1 → test (arm S c)ᵀ x ≤ C) (c : Fin m → ℝ) :
    test (arm S c)ᵀ x ≤ C * (c ⬝ᵥ c) := by
  rcases (Angle.nn c).eq_or_lt with h|h
  · have hc := dotProduct_self_eq_zero.mp h.symm
    simp [hc,arm_test]
  have hs := Real.sq_sqrt h.le
  have hu : (√(c ⬝ᵥ c))⁻¹ • c ⬝ᵥ (√(c ⬝ᵥ c))⁻¹ • c = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
      hs,inv_mul_cancel₀ h.ne']
  have he := hx _ hu
  rw [arm_smul,transpose_smul,test_scale,inv_pow,hs,inv_mul_le_iff₀ h,mul_comm] at he
  exact he

theorem arm_short_all [Nonempty H] [Nonempty Y] (hm : 0 < m) (hK : 2 ≤ K) (hs : Flat K S)
    (c : Fin m → ℝ) (x : H → ℝ) :
    test (arm S c)ᵀ x ≤ K^4 / (m : ℝ) * (x ⬝ᵥ x) * (c ⬝ᵥ c) :=
  arm_homogeneous (fun _ hc => arm_short hm hK hs hc x) c

private theorem pair_hit (U : Matrix H (Fin m) ℝ) (V : Matrix L (Fin m) ℝ)
    (x : H → ℝ) (y : L → ℝ) :
    flat (U * Vᵀ) ⬝ᵥ tens x y = (Uᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ y) := by
  rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec]
  simp only [flat,tens,dotProduct,Fintype.sum_prod_type,mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bell_read [Nonempty H] [Nonempty L] [Nonempty Y] (hm : 0 < m) (hK : 2 ≤ K)
    (ht : Flat K T) {x : H → ℝ} {y : L → ℝ}
    (hx : ∀ c, c ⬝ᵥ c = 1 → test (arm S c)ᵀ x ≤ 100 / (m : ℝ)^2)
    (hy : y ⬝ᵥ y ≤ 1) :
    test (bell K S T)ᵀ (tens x y) ≤ 100 / (m : ℝ)^2 := by
  have hk : 0 < K := by linarith
  have hp : 0 < armScale H Y m ^ 2 := by rw [armScale_sq]; positivity
  have he (j : Y) : ∑ i, (flat (S i * (T j)ᵀ) ⬝ᵥ tens x y)^2 ≤
      (100 / (m : ℝ)^2 / armScale H Y m ^ 2) * test (T j)ᵀ y := by
    have h := arm_homogeneous hx ((T j)ᵀ *ᵥ y)
    rw [arm_test,mul_comm] at h
    simp only [pair_hit]
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact h
  rw [bell_test,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => he j) (sq_nonneg _))
  rw [← mul_sum]
  have hb := (ht.sum_bound y).trans (mul_le_of_le_one_right (by positivity) hy)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (sq_nonneg _))
  rw [bellScale_sq,armScale_sq]
  have hk' : 1 ≤ K^4 := one_le_pow₀ (by linarith)
  field_simp
  exact hk'

end LogRank.Graft
