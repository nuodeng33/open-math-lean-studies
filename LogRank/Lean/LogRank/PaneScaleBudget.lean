module

public import LogRank.PaneScaleRoot
public import LogRank.PaneScaleIndex
public import LogRank.PaneScaleLog

/-! Explicit thresholds for the scale in a directed test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneScale

open Real
open scoped Classical
variable {d g K r e a b m : ℕ} {N : ℝ}


def coeff (d : ℕ) : ℝ := factor (power d) (width d)

def threshold (d : ℕ) : ℝ := (bottom d : ℝ)^(power d)

theorem coeff_pos (hd : 1000000 ≤ d) : 0 < coeff d :=
  factor_pos (power_pos hd) (lt_of_lt_of_le (by decide) (width_large d))

theorem threshold_one (hd : 1000000 ≤ d) : 1 ≤ threshold d := by
  have hh := bottom_power d
  have hp := power_pos hd
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ bottom d by omega))

theorem scale (hd : 1000000 ≤ d) (hN : threshold d ≤ N)
    (hr : log ((r:ℝ) + 1) ≤ coeff d * (log N)^2) :
    ∃ e g K : ℕ, Pulse.Budget d e g K ∧ 2^256 ≤ K ∧ e^8 ≤ K ∧ r ≤ K^e ∧
      (K:ℝ)^2000 ≤ N ∧ N ≤ 2*(K:ℝ)^2000 := by
  obtain ⟨g,hg,hn,hu⟩ := power_floor (power_pos hd) (bottom_power d) hN
  obtain ⟨e,he,hg',hb,hl,he'⟩ := find_exponent hd hg
  have hd' : 0 < d := by omega
  have h₂ : 2 ≤ g := (by decide : 2 ≤ 2^256).trans hl
  have hgk : g ≤ g^(8*d^2) := Nat.le_self_pow (by positivity) g
  have hw : 0 < width d := lt_of_lt_of_le (by decide) (width_large d)
  have hc := logarithm_rank (power_pos hd) hw he h₂ ((threshold_one hd).trans hN) hu hg' hr
  refine ⟨e,g,g^(8*d^2),hb,hl.trans hgk,he'.trans hgk,
    hc.trans (Nat.pow_le_pow_left hgk _),?_⟩
  rw [Nat.cast_pow,← pow_mul]
  exact ⟨hn,hu⟩

open Filter

theorem eventually_scale (hd : 1000000 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∀ r : ℕ,
      log ((r:ℝ) + 1) ≤ c * (log N)^2 →
        ∃ e g K : ℕ, Pulse.Budget d e g K ∧ 2^256 ≤ K ∧ e^8 ≤ K ∧ r ≤ K^e ∧
          (K:ℝ)^2000 ≤ N ∧ N ≤ 2*(K:ℝ)^2000 := by
  refine ⟨coeff d, coeff_pos hd, ?_⟩
  exact (eventually_ge_atTop (threshold d)).mono fun _ hN _ hr => scale hd hN hr

end LogRank.PaneScale
