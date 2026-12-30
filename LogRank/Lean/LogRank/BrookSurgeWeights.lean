module

public import LogRank.BrookSurgeLift

/-! Weighted occupation and the factor lost by the filtered differential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {p : FieldOf I} {w v β γ σ : I → ℝ} {c r : ℝ}

theorem load_nn (hg : ∀ i, 0 ≤ γ i) (d : ℕ) (F : FieldOf I) :
    0 ≤ load d γ F := sum_nonneg fun i _ => mul_nonneg (hg i) (sqMean_nn _)

theorem joint_weighted_start (hp : Within k p) (hv : ∀ i, 1/2 ≤ v i)
    (hb : ∀ i, 0 ≤ β i) (hg : ∀ i, β i ≤ γ i)
    (hc : 0 ≤ c) (hs : ∀ i, (σ i)^2 * β i ≤ c) (d : ℕ) :
    joint d (fun i => (σ i:ℂ) • start (β/v) p i) p ≤
      c * load d γ (p*p) := by
  rw [joint, vsq, load_square d γ hp, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [start, Pi.div_apply, smul_mul_assoc, scaled_sq, mul_comm (part i p) p]
  have he : σ i ^ 2 * (β i / v i) ^ 2 ≤ c * (4 * γ i) := by
    rw [show σ i ^ 2 * (β i / v i) ^ 2 =
        (σ i ^ 2 * β i) * ((v i)⁻¹ ^ 2 * β i) by rw [div_eq_mul_inv]; ring]
    exact mul_le_mul (hs i)
      (mul_le_mul (inverse_le hv i) (hg i) (hb i) (by norm_num))
      (mul_nonneg (sq_nonneg _) (hb i)) hc
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right he (sqMean_nn (N := d) (p * part i p))

theorem joint_b (hp : Within k p) (hv : ∀ i, 1/2 ≤ v i)
    (hb : ∀ i, 0 < β i) (hb' : ∀ i, β i ≤ 2) (hg : ∀ i, β i ≤ γ i) (d : ℕ) :
    joint d (start (β/v) p) p ≤ 2 * load d γ (p*p) := by
  have h := joint_weighted_start (σ := fun _ => 1) hp hv
    (fun i => (hb i).le) hg (c := 2) (by norm_num) (fun i => by simpa using hb' i) d
  simpa only [Complex.ofReal_one,one_smul] using h

theorem joint_sqrt (hp : Within k p) (hv : ∀ i, 1/2 ≤ v i)
    (hb : ∀ i, 0 < β i) (hg : ∀ i, β i ≤ γ i) (d : ℕ) :
    joint d (fun i => (↑((√(β i))⁻¹):ℂ) • start (β/v) p i) p ≤
      load d γ (p*p) := by
  refine (joint_weighted_start hp hv (fun i => (hb i).le) hg zero_le_one ?_ d).trans_eq
    (one_mul _)
  intro i
  rw [inv_pow, sq_sqrt (hb i).le, inv_mul_cancel₀ (hb i).ne']

theorem loss_bound {s a : ℝ} (hs : 0 < s) (hs' : s ≤ 2)
    (ha : a ≤ 1) (hl : 2 * (1-a) ≤ s) (r : ℝ) :
    ((√s)⁻¹ * ((1-a)/r))^2 ≤ (r^2)⁻¹ := by
  rw [mul_pow, inv_pow, sq_sqrt hs.le, div_eq_mul_inv, mul_pow, inv_pow,
    ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [inv_mul_le_iff₀ hs, mul_one]
  have hp : 0 ≤ a := by linarith only [hl, hs']
  nlinarith only [hl, ha, hs, mul_nonneg hp (sub_nonneg.mpr ha)]

end SourceProof

end LogRank.Square.Fast.Brook
