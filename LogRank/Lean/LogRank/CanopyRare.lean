module

public import LogRank.CanopyDecay

/-! A multiplicative gain on half an exceptional set bounds its original mass. -/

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

theorem priced_area {b : ℝ} (hu : U.Nonempty) (hn : W.Nonempty)
    (hr : (U.card:ℝ) * exp (-b) < V.card) (hs : V.card ≤ 2 * W.card) :
    log ((U.card:ℝ) / W.card) < b + 1 := by
  have hp : 0 < (V.card:ℝ) := (mul_pos (card_real hu) (exp_pos _)).trans hr
  have h1 := Real.log_lt_log (mul_pos (card_real hu) (exp_pos _)) hr
  rw [Real.log_mul (card_real hu).ne' (exp_pos _).ne',log_exp] at h1
  have h2 : (V.card:ℝ) / W.card ≤ 2 :=
    (div_le_iff₀ (card_real hn)).mpr (by exact_mod_cast hs)
  have h3 := log_le_sub_one_of_pos (div_pos hp (card_real hn))
  rw [Real.log_div hp.ne' (card_real hn).ne'] at h3
  rw [Real.log_div (card_real hu).ne' (card_real hn).ne']
  linarith only [h1,h2,h3]

theorem Stable.rare (h : Stable f L c U T) (hfit : Fit f U T c x y)
    (hl : 0 ≤ L) (hδ : 0 < δ) (hd : δ ≤ 1/4)
    {D : Finset X} {u : X → J → ℝ} {v : Y → J → ℝ}
    (hf : Fit f D T (factor δ*c) u v) (hs : V.card ≤ 2*D.card) :
    (V.card:ℝ) ≤ (U.card:ℝ) * exp (2 - L*(δ/16)) := by
  rw [← neg_sub]
  by_contra! hh
  have hh' := priced_area hfit.row hf.row hh hs
  have he := (mul_le_mul_of_nonneg_left (log_gain hδ hd) hl).trans
    (h.price hfit.pos (gain_pos hδ hd) hfit.row hf)
  linarith only [he,hh']

end LogRank.Canopy
