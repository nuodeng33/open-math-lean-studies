module

public import StructureCompetition.BinaryForms.LogBand

/-! Combining the three ordinate estimates bounds the weighted curvature by a logarithmic allowance. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {A : ℕ → ℂ} {P : ℝ[X]} {S : Finset ℝ} {b t : ℝ}

theorem chord_cost {f : ℝ → ℝ} {a u w g : ℝ} (h : logChord t f) (ht : t∈Ioo (0:ℝ) 1)
    (hc : a-w≤f t) (hl : f (t/4)≤a-g+u) (hr : f 1≤a+u) :
    (-log t)*g≤(-log t+log 4)*(u+w) := by
  have hp := (Real.log_neg ht.1 ht.2).le
  have hb := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  unfold logChord at h
  linarith only [h,mul_le_mul_of_nonneg_left hc (add_nonneg (neg_nonneg.mpr hp) hb),
    mul_le_mul_of_nonneg_left hl (neg_nonneg.mpr hp),mul_le_mul_of_nonneg_left hr hb]

theorem Dominant.curvature (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 0<d) (hb : Balanced d P)
    (he : t=relativeMode d k) (ht : t∈Ioo (0:ℝ) 1) :
    (-log t)*(9*d*t^2/32)≤(-log t+log 4)*log (2*(d+1:ℝ)^3/t) := by
  have hp : 0<relativeMode d k := he ▸ ht.1
  obtain ⟨z,hz,hl⟩ := g.log_band_lower ha hd hb ht hp
  rw [←he] at hl
  have hr := g.log_band_end ha h hd hb he ht z
  have hs := g.log_band_upper ha h hd hb (quarter_mode ht)
    (by rw [←he];linarith only [ht.1]) hz
  have hh := chord_cost (h.mode_chord hd ha hz ht) ht
    (a := frequencyPhase d k t) (w := log 2+log (d+1)-log t)
    (g := 9*d*t^2/32) (by linarith only [hl]) (by linarith only [hs,phase_gap hd he ht]) hr
  rw [Real.log_div (by positivity) ht.1.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [hh]

theorem Dominant.curvature_explicit (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P)
    (he : t=relativeMode d k) (ht : t∈Icc (1/48:ℝ) (99/100)) :
    (-log t)*(9*d*t^2/32)<(-log t+log 4)*(47*d/10^6) := by
  have hi : t∈Ioo (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hp := hi.1
  have hn := add_pos (neg_pos.mpr (Real.log_neg hp hi.2))
    (Real.log_pos (by norm_num : (1:ℝ)<4))
  refine (g.curvature ha h (by omega) hb he hi).trans_lt (mul_lt_mul_of_pos_left ?_ hn)
  refine lt_trans (Real.log_lt_log (by positivity) ?_) (log_curvature_margin hd)
  rw [div_lt_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left ht.1 (show 0≤(d+1:ℝ)^3 by positivity),
    show 0<(d+1:ℝ)^3 by positivity]

end
end StructureCompetition.BinaryForms
