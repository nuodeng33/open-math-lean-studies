module

public import LogRank.TurnsWorst

/-! The rank exponent for protocols that can choose the length of every run adaptively. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open Filter Topology

/-- Worst depth of the original binary protocol trees, at exact real
rank r, allowing k changes of speaker including the output. -/
theorem tree_exponent (hk : 1 ≤ k) :
    Tendsto (fun r : ℕ => log (cost k r:ℝ) / log ((r:ℝ)+1)) atTop (𝓝 (k:ℝ)⁻¹) := by
  have ht : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun r : ℕ => (k:ℝ)⁻¹ - log 16 / log ((r:ℝ)+1)) atTop (𝓝 (k:ℝ)⁻¹) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x:=(k:ℝ)⁻¹)).sub (ht.const_div_atTop (log 16)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (exponent hk)
  · filter_upwards [eventually_ge_atTop (2*17^k),ht.eventually (eventually_gt_atTop 0)]
      with r hr hp
    have h := log_le_log (by positivity) (cost_floor hk hr)
    have hd := (by positivity : 0 < ((r:ℝ)+1)^(k:ℝ)⁻¹).trans_le (cost_floor hk hr)
    rw [log_rpow (by positivity),log_mul (by norm_num)
      (pos_of_mul_pos_right hd (by norm_num)).ne'] at h
    rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hp]
    linarith only [h]
  filter_upwards [eventually_ge_atTop (2*17^k)] with r hr
  have hd := (by positivity : 0 < ((r:ℝ)+1)^(k:ℝ)⁻¹).trans_le (cost_floor hk hr)
  exact div_le_div_of_nonneg_right
    (log_le_log (pos_of_mul_pos_right hd (by norm_num)) (by exact_mod_cast cost_le hk r))
    (log_nonneg (by simp))

end LogRank.Turns
