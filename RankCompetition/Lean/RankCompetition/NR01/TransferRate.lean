module

public import RankCompetition.NR01.TransferCell
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Asymptotic consequences for the matrix in the original statement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter
open scoped Topology
namespace RankCompetition.NR01.Transfer

def growth : ℝ := (√325 + 1)/9

theorem rate_limit :
    Tendsto (fun n : ℕ => growth * (1-3/2*(log (log n)/log n)) -
      offset constant/log n) atTop (𝓝 growth) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have h₂ : Tendsto (fun n : ℕ => offset constant/log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have h₃ : Tendsto (fun n : ℕ => 1-3/2*(log (log n)/log n)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (h₁.const_mul (3/2))
  simpa only [mul_one,sub_zero] using (h₃.const_mul growth).sub h₂

theorem eventual_rate {c : ℝ} (hc : c < growth) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, Factors (slack n) r → c * log n ≤ r := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rate_limit.eventually (Ioi_mem_nhds hc),h.eventually (eventually_ge_atTop 16)]
    with n ha hn
  intro r hf
  have hx : 0 < log n := by linarith
  change c < growth * (1-3/2*(log (log n)/log n)) - offset constant/log n at ha
  refine le_trans (mul_le_mul_of_nonneg_right ha.le hx.le) ?_
  have he : (growth * (1-3/2*(log (log n)/log n)) - offset constant/log n) * log n =
      growth * (log n-3/2*log (log n)) - offset constant := by
    field_simp
  rw [he]
  exact logarithmic_lower hn hf

theorem bits_lower : (1.46544:ℝ) < growth * log 2 := by
  have hs : (18.02775:ℝ) < √325 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325), Real.sqrt_nonneg 325]
  have hm := mul_lt_mul_of_pos_right (show (18.02775+1)/9 < growth by unfold growth;linarith)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [hm, Real.log_two_gt_d9]

theorem exceeds_vertex_rate : 4/(3*log 3-2*log 2) < growth := by
  have h : 1.9 < 3*log 3-2*log 2 := by linarith only [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have hs : (18:ℝ) < √325 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325), Real.sqrt_nonneg 325]
  rw [div_lt_iff₀ (by linarith : 0 < 3*log 3-2*log 2)]
  apply lt_trans _ (mul_lt_mul_of_pos_right (show 19/9 < growth by unfold growth;linarith)
    (show 0 < 3*log 3-2*log 2 by linarith))
  linarith

/-- Coefficient in bits. This statement quantifies over arbitrary real factors. -/
theorem eventual_bits :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, Factors (slack n) r →
      1.46544 * (log n/log 2) ≤ r := by
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventual_rate ((div_lt_iff₀ hp).mpr bits_lower)] with n hn
  intro r hf
  convert hn r hf using 1
  ring

end RankCompetition.NR01.Transfer
