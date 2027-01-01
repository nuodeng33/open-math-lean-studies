module

public import LogRank.PulseThreshold

/-! Collect a matching scale for an arbitrary admissible singular frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {a : ℝ}

structure Price (d e t K m : ℕ) (a : ℝ) : Prop where
  frost : Frost.Scale d (index d e) t
  thirty : t^30 ≤ K
  large : t^d ≤ K^3300
  rank : K^(e+3000) ≤ t^(index d e)
  cost : 2 * √(m:ℝ) / a ≤ ((t^d:ℕ):ℝ)
  strength : a^2/(K:ℝ)^8 ≤ (m:ℝ) * (((t:ℝ)^(2*d+30))⁻¹ / 2)

theorem price (h : Budget d e g K) (hm : 0 < m) (hm' : m ≤ K^3000)
    (ha : 0 < a) (hlo : 1 ≤ (K:ℝ)^1210*a) (hhi : a ≤ 2) :
    ∃ t, Price d e t K m a := by
  obtain ⟨u,hp,hu,hl,hh⟩ := choose_power h hm hm' ha hlo hhi
  have hs := h.frost hp
  have ht := h.match_thirty hu
  refine ⟨g^(u*8*d),hs,ht,?_,h.match_rank hp,?_,
    threshold_eight h.real hm ha hs.pos ht ?_⟩
  · exact (h.match_power u).trans_le (pow_le_pow_right₀ (show 1 ≤ K from h.pos) hu)
  · rw [h.match_power,Nat.cast_pow]
    exact hl
  rw [← Nat.cast_pow,h.match_power,Nat.cast_pow]
  exact hh

end LogRank.Pulse
