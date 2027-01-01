module

public import LogRank.GraftBase

/-! Tests in one direction of the common auxiliary index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {K : ℝ} {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}
  {Q : Matrix Z (H × L) ℝ}

theorem armScale_sq (H Y : Type) [Fintype H] [Fintype Y] (m : ℕ) :
    armScale H Y m ^ 2 = (Fintype.card H : ℝ) / ((m : ℝ) * Fintype.card Y) := by
  exact Real.sq_sqrt (by positivity)

theorem bellScale_sq (H L Y : Type) [Fintype H] [Fintype L] [Fintype Y] (m : ℕ) (K : ℝ) :
    bellScale H L Y m K ^ 2 =
      (Fintype.card H : ℝ) * Fintype.card L / ((m : ℝ) * (Fintype.card Y : ℝ)^2 * K^8) := by
  exact Real.sq_sqrt (by positivity)

theorem arm_test (S : Y → Matrix H (Fin m) ℝ) (c : Fin m → ℝ) (x : H → ℝ) :
    test (arm S c)ᵀ x = armScale H Y m ^ 2 *
      ∑ i, (((S i)ᵀ *ᵥ x) ⬝ᵥ c)^2 := by
  have he (i : Y) : ((arm S c)ᵀ *ᵥ x) i = armScale H Y m * (((S i)ᵀ *ᵥ x) ⬝ᵥ c) := by
    rw [← show x ⬝ᵥ (S i *ᵥ c) = ((S i)ᵀ *ᵥ x) ⬝ᵥ c from by
      rw [dotProduct_mulVec,← mulVec_transpose],dotProduct_comm x]
    simp only [arm,mulVec,dotProduct,transpose_apply,of_apply,mul_sum,sum_mul,mul_assoc]
  rw [test,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [he,← sq,mul_pow]

variable [Nonempty Y]

theorem Flat.sum_bound (hs : Flat K S) (x : H → ℝ) :
    ∑ i, test (S i)ᵀ x ≤
      (Fintype.card Y : ℝ) * (K^4 / Fintype.card H) * (x ⬝ᵥ x) := by
  have h := hs x
  rw [avg,card_univ,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

theorem arm_mass (hm : 0 < m) (hs : Thin S) {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) :
    Angle.mass (arm S c) ≤ 4 * (Fintype.card H : ℝ) / (m : ℝ)^2 := by
  have he : Angle.mass (arm S c) = armScale H Y m ^ 2 * ∑ i, test (S i) c := by
    rw [← Angle.mass_trans,Angle.mass_sum]
    simp only [arm,transpose_apply,of_apply,mul_pow,test,dotProduct,mul_sum,← sq]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => hs i c) (sq_nonneg _))
  rw [hc,mul_one,sum_const,card_univ,nsmul_eq_mul,armScale_sq]
  exact le_of_eq (by field_simp)

variable [Nonempty H]

theorem arm_short (hm : 0 < m) (hK : 2 ≤ K) (hs : Flat K S)
    {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) (x : H → ℝ) :
    test (arm S c)ᵀ x ≤ K^4 / (m : ℝ) * (x ⬝ᵥ x) := by
  have hk : 0 < K := by linarith
  rw [arm_test]
  have h (i : Y) : (((S i)ᵀ *ᵥ x) ⬝ᵥ c)^2 ≤ test (S i)ᵀ x := by
    exact (Angle.cs _ _).trans_eq (by rw [hc,mul_one]; rfl)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i _ => h i).trans (hs.sum_bound x)) (sq_nonneg _))
  rw [armScale_sq]
  exact le_of_eq (by field_simp)

end LogRank.Graft
