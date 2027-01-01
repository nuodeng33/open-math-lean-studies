module

public import LogRank.GroveSmall

/-! A cubic height threshold at every fixed separation scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

def limit (a d r : ℕ) := 8192*d^2*(a+3)*(height r)^3

theorem height_log (r : ℕ) : log ((r:ℝ)+1) ≤ height r := by
  have hu : (r:ℝ)+1 ≤ (2:ℝ)^(height r) := by
    exact_mod_cast (show r+1 ≤ 2^height r from lt_two_height r)
  apply (Real.log_le_log (by positivity) hu).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_two_lt_d9])

theorem total_bits (hk : 1 ≤ k) (hu : 1 ≤ u) :
    k * (512*u*k^2 + 128*(8*u*k)*(k+3) + k + 8) + 4 ≤ 8192*u*k^3 := by
  have h₀ : 1 ≤ u*k^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₁ := Nat.mul_le_mul_left (u*k^2) hk
  have h₂ := Nat.mul_le_mul_left (k^2) (show 1 ≤ u*k from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h₃ := Nat.mul_le_mul_left k (show 1 ≤ u*k^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
  nlinarith only [h₀,h₁,h₂,h₃]

theorem protocol_price (hd : 2 ≤ d) :
    SignTest.total (8*d^2*reserve a r) (512*d^2*reserve a r*height r) r ≤ limit a d r := by
  have h0 : 1 ≤ d^2*(a+3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := total_bits (height_pos r) h0
  unfold SignTest.total SignTest.perStep limit reserve
  convert h using 1 <;> ring

theorem charge (a d r : ℕ) :
    price d (reserve a r) * (height r : ℝ) ≤
      ((512*d^2*reserve a r*height r:ℕ):ℝ) := by
  unfold price
  push_cast
  exact le_rfl

theorem square (a d r : ℕ) :
    (8 * (d:ℝ)^2)^2 ≤ ((8*d^2*reserve a r:ℕ):ℝ)^2 := by
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast positive a r)) _

end LogRank.Grove
