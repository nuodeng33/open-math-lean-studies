module

public import SignBudget.CornerHorner

@[expose] public section
set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four.Corner

variable {x r s : ℝ}

private theorem G0_lo (hr : r ∈ Icc (0:ℝ) 1) : -1.4 ≤ G0 r := by
  have h₀ : 1.08 ≤ A0 := by norm_num [A0]
  have h₁ := H0_bound.size r (abs_le.mpr (by constructor <;> linarith [hr.1,hr.2]))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hr.1
  unfold G0
  linarith [hr.2]

private theorem G1_bound (hr : r ∈ Icc (0:ℝ) 1) : |G1 r| ≤ 0.00004 := by
  have h₀ : |A1| ≤ 0.00003 := by norm_num [A1]
  have h₁ := H1_bound.size r (abs_le.mpr (by constructor <;> linarith [hr.1,hr.2]))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hr.1]
  linarith [mul_le_mul hr.2 h₁ (abs_nonneg _) zero_le_one]

private theorem G2_lo (hr : r ∈ Icc (0:ℝ) 1) : 0.166 ≤ G2 r := by
  have h₀ : 0.1661 ≤ A2 := by norm_num [A2]
  have h₁ := H2_bound.size r (abs_le.mpr (by constructor <;> linarith [hr.1,hr.2]))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hr.1
  unfold G2
  linarith [hr.2]

private theorem G3_bound (hr : r ∈ Icc (0:ℝ) 1) : |G3 r| ≤ 0.00000000484 := by
  have h₀ : |A3| ≤ 0.000000004839 := by norm_num [A3]
  have h₁ := H3_bound.size r (abs_le.mpr (by constructor <;> linarith [hr.1,hr.2]))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hr.1]
  linarith [mul_le_mul hr.2 h₁ (abs_nonneg _) zero_le_one]

theorem F_lo (x : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    G0 r - 0.00004*|x| + 0.15*x^2 ≤ F x r := by
  have h₀ : 0.0000000000000004 ≤ A4 := by norm_num [A4]
  have h₁ : -(0.00004*|x|) ≤ G1 r*x := (abs_le.mp (show |G1 r*x| ≤ _ from by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (G1_bound hr) (abs_nonneg x))).1
  have h₃ : -(0.00000000484*|x|) ≤ G3 r*x := (abs_le.mp (show |G3 r*x| ≤ _ from by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (G3_bound hr) (abs_nonneg x))).1
  have hs := sq_nonneg (0.00000002*|x| - 0.121)
  rw [sub_sq,mul_pow,sq_abs] at hs
  have h : 0.15 ≤ G2 r + G3 r*x + A4*x^2 := by
    linarith only [h₃,hs,G2_lo hr,mul_le_mul_of_nonneg_right h₀ (sq_nonneg x)]
  unfold F
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

theorem base_pos (x : ℝ) : 0 < F x 0 := by
  have h₀ : 1 < G0 0 := by norm_num [G0,A0]
  have hs := sq_nonneg (|x|-0.0002)
  rw [sub_sq,sq_abs] at hs
  linarith [F_lo x (left_mem_Icc.mpr zero_le_one),sq_nonneg x]

theorem out_pos (hx : 4 ≤ |x|) (hr : r ∈ Icc (0:ℝ) 1) : 0 < F x r := by
  have hs := sq_nonneg (|x|-0.0004)
  rw [sub_sq,sq_abs] at hs
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hx 2
  rw [sq_abs] at hl
  linarith [F_lo x hr,G0_lo hr]

theorem end_neg : F 0 1 < 0 := by
  have h₀ : A0 ≤ 1.09 := by norm_num [A0]
  have h₁ := abs_le.mp (H0_bound.size 1 (by norm_num))
  simp only [F,G0,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  linarith

private theorem variation {f : ℝ → ℝ} {M : ℝ} (hf : Bound f M) (hm : M ≤ 0.002)
    (hr : |r| ≤ 2) (hs : |s| ≤ 2) (hrs : s < r) {y K : ℝ} (hy : |y| ≤ K) :
    (r*f r - s*f s)*y ≤ 0.006*(r-s)*K := by
  apply le_of_abs_le
  rw [abs_mul]
  have h := (hf.relax hm).times hr hs
  rw [abs_of_pos (sub_pos.mpr hrs)] at h
  exact mul_le_mul (show |r*f r-s*f s| ≤ 0.006*(r-s) by linarith) hy
    (abs_nonneg _) (by have := sub_pos.mpr hrs; positivity)

theorem decreasing (hx : |x| ≤ 4) (hr : |r| ≤ 2) (hs : |s| ≤ 2) (hrs : s < r) :
    F x r < F x s := by
  have hx₂ : |x^2| ≤ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by norm_num)
  have hx₃ : |x^3| ≤ 64 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans (by norm_num)
  have h₀ := variation H0_bound le_rfl hr hs hrs (by norm_num : |(1:ℝ)| ≤ 1)
  have h₁ := variation H1_bound (by norm_num) hr hs hrs hx
  have h₂ := variation H2_bound (by norm_num) hr hs hrs hx₂
  have h₃ := variation H3_bound (by norm_num) hr hs hrs hx₃
  unfold F G0 G1 G2 G3
  linarith only [h₀,h₁,h₂,h₃,hrs]

theorem continuous_F : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
  simp only [F,G0,G1,G2,G3,H0,H1,H2,H3]
  fun_prop

end SignBudget.Four.Corner
