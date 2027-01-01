module

public import LogRank.CanopyRank

/-! A multiplicative improvement in the sign amplitude has an exponential price in area. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

def factor (δ : ℝ) := (1 + δ/2) * (1 - δ/4)

theorem gain (hp : 0 < δ) (hd : δ ≤ 1/4) : 1 + δ/8 ≤ factor δ ∧ factor δ ≤ 2 := by
  unfold factor
  constructor <;> nlinarith

theorem gain_pos (hp : 0 < δ) (hd : δ ≤ 1/4) : 0 < factor δ :=
  lt_of_lt_of_le (by positivity) (gain hp hd).1

theorem log_gain (hp : 0 < δ) (hd : δ ≤ 1/4) : δ / 16 ≤ log (factor δ) := by
  have hh := gain_pos hp hd
  have h := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at h
  obtain ⟨hl,hu⟩ := gain hp hd
  have ht : (factor δ)⁻¹ ≤ 1 - δ/16 := by
    rw [inv_le_iff_one_le_mul₀ hh]
    nlinarith
  linarith only [ht,h]

theorem Stable.price (h : Stable f L c U T) (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    (hu : U.Nonempty) {u : X → J → ℝ} {v : Y → J → ℝ}
    (hf : Fit f V T (d*c) u v) :
    L * log d ≤ log ((U.card:ℝ) / V.card) + 1 := by
  have h₀ := h hf
  unfold score at h₀
  rw [Real.log_mul hd.ne' hc.ne'] at h₀
  rw [Real.log_div (card_real hu).ne' (card_real hf.row).ne']
  linarith only [h₀]

end LogRank.Canopy
