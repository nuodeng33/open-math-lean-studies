module

public import LogRank.PaneFlowRegular

/-! Passing fixed test bounds to a sublist after the two spectral choices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K : ℕ} {T U : Finset Y} {v : Y → H → ℝ} {t : ℝ}

theorem level_price {k : ℝ} (hk : 1024 ≤ k) :
    8 * (1+k^70000) ≤ k^160000 * (1 / k^80000) := by
  have hp := pos hk
  have he : k^160000 * (1 / k^80000) = k^80000 := by
    rw [show 160000 = 80000 + 80000 by decide,pow_add,mul_assoc,
      mul_one_div_cancel (by positivity),mul_one]
  rw [he]
  linarith only [gap hk (by decide : 70000 < 80000),above hk 70000]

theorem Steady.level (h : Steady K T v) (hK : 2^256 ≤ K) (A : Matrix Z H ℝ)
    (ha : Contractive A)
    (ht : 2 * avg T (fun i => test A (v i)) + 1 / (K:ℝ)^80000 ≤ t) :
    (∑ i ∈ T, if t < test A (v i) then (1:ℝ) else 0) ≤ T.card * exp (-(K:ℝ)^70000) := by
  have hk := big hK
  have hp := pos hk
  have hq : 0 < (K:ℝ)^160000 := by positivity
  have hl := Regular.controlled h hq ha
  simp only [test_mul] at hl
  have hz := hl.tail h.1 ((K:ℝ)^70000) (z := (K:ℝ)^160000 * ((1/2:ℝ)^2 * t)) (by
    rw [avg_mul]
    have hu := mul_le_mul_of_nonneg_left ht hq.le
    rw [mul_add] at hu
    linarith only [hu,level_price hk])
  simp only [mul_lt_mul_iff_right₀ hq,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<(1/2)^2)] at hz
  rw [avg,div_le_iff₀ (card_real h.1),mul_comm] at hz
  exact hz

theorem event_on {p : Y → Prop} [DecidablePred p] {r : ℝ}
    (hu : U ⊆ T) (h : (∑ i ∈ T, if p i then (1:ℝ) else 0) ≤ r) :
    (∑ i ∈ U, if p i then (1:ℝ) else 0) ≤ r :=
  (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by split <;> norm_num)).trans h

theorem Steady.pass (h : Steady K T v) (hK : 2^256 ≤ K) (A : Matrix Z H ℝ)
    (ha : Contractive A)
    (ht : 2 * avg T (fun i => test A (v i)) + 1 / (K:ℝ)^80000 ≤ t)
    (hu : U ⊆ T) (hc : (T.card:ℝ) ≤ U.card * (K:ℝ)^1202) :
    (∑ i ∈ U, if t < test A (v i) then (1:ℝ) else 0) ≤ U.card * exp (-(K:ℝ)^60000) := by
  apply (event_on hu (h.level hK A ha ht)).trans
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_shift (big hK) (by decide) (by decide)) (Nat.cast_nonneg _)

end LogRank.PaneFlow
