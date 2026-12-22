module

public import MatrixCertificates.Taylor32Target

/-! Binomial coefficients and exact nearest-dyadic error for the centered Taylor polynomial. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

def derangement (n : ℕ) : ℚ := (n.factorial : ℚ) *
  ∑ k ∈ Finset.range (n+1), (-1:ℚ)^k / (k.factorial:ℚ)

theorem coeff_binomial (j : Fin 33) :
    normalized.coeff j.val =
      (((Nat.choose 32 j.val : ℚ) * derangement (32-j.val) / (24:ℚ)^(32-j.val) : ℚ) : ℝ) := by
  have h : ∀ i : Fin 33, coeffQ i.val =
      (Nat.choose 32 i.val : ℚ) * derangement (32-i.val) / (24:ℚ)^(32-i.val) := by decide +kernel
  rw [normalized_coeff,h j]

theorem max_error :
    (∀ i : Fin 33, |(target i:ℚ) - scale * coeffQ i.val| ≤
      6299288565754553 / 13177032454057536) ∧
    |(target 2:ℚ) - scale * coeffQ 2| = 6299288565754553 / 13177032454057536 := by
  decide +kernel

theorem nearest (i : Fin 33) :
    |(target i:ℝ) - (2:ℝ)^80 * normalized.coeff i.val| < 1 / 2 := by
  have h : |(target i:ℚ) - (2:ℚ)^80 * coeffQ i.val| < 1/2 := by
    have h := (max_error.1 i).trans_lt (by norm_num : (6299288565754553:ℚ) /
      13177032454057536 < 1/2)
    simpa only [scale,Int.cast_pow,Int.cast_ofNat] using h
  rw [normalized_coeff]
  have hR := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hR
  exact hR

theorem unique_nearest (i : Fin 33) (k : ℤ) (hk : k ≠ target i) :
    |scaled (target i) - normalized.coeff i.val| < |scaled k - normalized.coeff i.val| := by
  let z := normalized.coeff i.val
  have ht := nearest i
  have h1 : (1:ℝ) ≤ |(k:ℝ) - target i| := by
    exact_mod_cast (show (1:ℤ) ≤ |k - target i| by
      have hp : (0:ℤ) < |k - target i| := abs_pos.mpr (sub_ne_zero.mpr hk)
      omega)
  have ht' := abs_sub_le (k:ℝ) ((2:ℝ)^80 * z) (target i)
  rw [abs_sub_comm ((2:ℝ)^80 * z) (target i : ℝ)] at ht'
  have he (a : ℤ) : |scaled a - z| = |(a:ℝ) - (2:ℝ)^80 * z| / (2:ℝ)^80 := by
    rw [scaled,scale,Int.cast_pow,Int.cast_ofNat,div_sub' (by positivity),abs_div,
      abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
  change |scaled (target i) - z| < |scaled k - z|
  rw [he,he]
  apply div_lt_div_of_pos_right _ (by positivity)
  change |(target i:ℝ) - (2:ℝ)^80 * z| < 1 / 2 at ht
  apply ht.trans
  by_contra! hn
  have hh := (h1.trans ht').trans_lt (add_lt_add_of_le_of_lt hn ht)
  norm_num at hh

end MultiplicationBudget.Taylor32.Paper
