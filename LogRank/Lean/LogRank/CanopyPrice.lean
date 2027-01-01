module

public import LogRank.CanopyBits

/-! A single polynomial in the discrete scale covers the protocol budget. -/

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
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

theorem total_aux {t u k : ℝ} (hk : 1024 ≤ k) (hu : 1 ≤ u)
    (ht : 0 ≤ t) (hh : t ≤ k^2) :
    t * (u + 128*u*(t+3) + t+8) + 4 ≤ u * k^5 := by
  have hp : 0 < k := by linarith
  have h0 : 4 ≤ k^2 := by nlinarith
  have hv : u + 128*u*(t+3) + t+8 ≤ 300*u*k^2 := by
    linarith only [hh,hu,h0,mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ u),
      mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ u),
      mul_le_mul_of_nonneg_right hu (sq_nonneg k)]
  have he := mul_le_mul hh hv (by positivity) (sq_nonneg _)
  have h4 : 1 ≤ u*k^4 := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
  linarith only [he,h4,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ u*k^4)]

theorem total_cap (hk : 2^256 ≤ K) (hq : q ≤ K) (hr : r+1 ≤ K^q) :
    SignTest.total (K^204004) (K^204004) r ≤ K^204009 := by
  have hk' : 1024 ≤ (K:ℝ) := by
    exact_mod_cast (le_trans (by decide : 1024 ≤ (2:ℕ)^256) hk)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [SignTest.total,SignTest.perStep]
  push_cast
  rw [show (K:ℝ)^204009 = (K:ℝ)^204004 * K^5 by rw [← pow_add]]
  exact total_aux hk' (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _)
    (by exact_mod_cast bits hk hq hr)

end LogRank.Canopy
