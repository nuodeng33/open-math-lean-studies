module

public import LogRank.GraftCost

/-! Single mesh point tail and deterministic perturbation to nearby unit vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {X H Y : Type} [Fintype H] [Fintype Y]
  {K m n : ℕ} {x : X → H → ℝ} {U W : Finset X} {S : Y → Matrix H (Fin m) ℝ}

set_option exponentiation.threshold 70000

private theorem mass_scaled {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (a : ℝ) :
    Angle.mass (a • A) = a^2 * Angle.mass A := by
  simp only [Angle.mass_sum,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_sum]

variable [Nonempty H] [Nonempty Y]

private theorem scaled_short (hK : 10^10 ≤ K) (hm : 0 < m) (hs : Flat (K:ℝ) S)
    {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) :
    Contractive (((K:ℝ)^2)⁻¹ • (arm S c)ᵀ) := by
  have hk : 0 < (K:ℝ) := by linarith only [four_le hK]
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  intro v
  rw [test_scale,inv_pow,← pow_mul,inv_mul_le_iff₀ (by positivity)]
  exact (arm_short hm (by linarith only [four_le hK]) hs hc v).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hp) (Angle.nn _))

private theorem tail_point (hK : 10^10 ≤ K) (hm : 0 < m) (hmK : m ≤ K^3000)
    (ho : Thin S) {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) {v : H → ℝ}
    (hb : 17 / (m:ℝ)^2 < test (arm S c)ᵀ v) :
    4 * Angle.mass (((K:ℝ)^2)⁻¹ • (arm S c)ᵀ) / Fintype.card H + 1 / (K:ℝ)^64000 <
      test (((K:ℝ)^2)⁻¹ • (arm S c)ᵀ) v := by
  have hk : 0 < (K:ℝ) := by linarith only [four_le hK]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht : (m:ℝ) ≤ (K:ℝ)^3000 := by exact_mod_cast hmK
  have h₁ := arm_mass hm ho hc
  have h₂ := floor_cost (four_le hK) hp ht
  rw [mass_scaled,Angle.mass_trans,test_scale,inv_pow,← pow_mul,lt_inv_mul_iff₀ (by positivity)]
  apply lt_of_le_of_lt _ hb
  rw [mul_add]
  calc
    _ = 4 * Angle.mass (arm S c) / Fintype.card H + (K:ℝ)^4 / (K:ℝ)^64000 := by
      congr 1 <;> field_simp
    _ ≤ 4 * (4 * (Fintype.card H : ℝ) / (m:ℝ)^2) / Fintype.card H + 1 / (m:ℝ)^2 :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)) h₂
    _ = _ := by field_simp; ring

theorem arm_tail (hx : Tail K U x) (hw : W ⊆ U)
    (hK : 10^10 ≤ K) (hm : 0 < m) (hmK : m ≤ K^3000)
    (hs : Flat (K:ℝ) S) (ho : Thin S) {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) :
    (∑ i ∈ W, if 17 / (m:ℝ)^2 < test (arm S c)ᵀ (x i) then (1:ℝ) else 0)
      ≤ (U.card:ℝ) * exp (-(K:ℝ)^60000) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => by split <;> norm_num))
  apply le_trans _ (hx _ (scaled_short hK hm hs hc))
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    rw [ite_eq_left (tail_point hK hm hmK ho hc h)]
  · split <;> norm_num

omit [Nonempty H] [Nonempty Y] in
private theorem arm_triangle (S : Y → Matrix H (Fin m) ℝ) (c d : Fin m → ℝ) (v : H → ℝ) :
    test (arm S c)ᵀ v ≤ 2 * (test (arm S d)ᵀ v + test (arm S (c-d))ᵀ v) := by
  rw [arm_sub,transpose_sub,test,test,test,sub_mulVec]
  have h := Angle.nn ((arm S c)ᵀ *ᵥ v - (2:ℝ) • ((arm S d)ᵀ *ᵥ v))
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h ⊢
  linarith only [h]

theorem arm_near (hK : 10^10 ≤ K) (hm : 0 < m) (hmK : m ≤ K^3000)
    (hs : Flat (K:ℝ) S) {v : H → ℝ} (hv : v ⬝ᵥ v ≤ 1)
    {c d : Fin m → ℝ} (hc : (c-d) ⬝ᵥ (c-d) ≤ (m:ℝ) / ((K^8000:ℕ):ℝ)^2)
    (hd : test (arm S d)ᵀ v ≤ 17 / (m:ℝ)^2) :
    test (arm S c)ᵀ v ≤ 100 / (m:ℝ)^2 := by
  have ht : (m:ℝ) ≤ (K:ℝ)^3000 := by exact_mod_cast hmK
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Nat.cast_pow] at hc
  have h := arm_short_all hm (by linarith only [four_le hK]) hs (c-d) v
  have he := (h.trans (mul_le_mul (mul_le_of_le_one_right (by positivity) hv)
    hc (Angle.nn _) (by positivity))).trans (rounding_cost (four_le hK) hp ht)
  apply le_trans (arm_triangle S c d v)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hd he) (by norm_num : (0:ℝ) ≤ 2))
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end LogRank.Graft
