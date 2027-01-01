module

public import LogRank.BasinSharp

/-! Reduce the width of each spectral window and recover a quadratic saving in the rate gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

open Fire
set_option exponentiation.threshold 7000

variable {L : ℝ} {d m : ℕ}

def span (L : ℝ) (m : ℕ) := (1/(m:ℝ))^2 * windowScale L m

theorem span_room (hm : 1 ≤ m) (hL : (2:ℝ)^6400 ≤ L)
    (hc : 2^400*((m:ℝ)+1)^6 ≤ L) (hd : (d:ℝ) ≤ L^(m+1)) :
    2 ≤ span L m ∧ (d:ℝ) ≤ ((span L m)^2)^(16^(m+1)) := by
  have hm₀ : 0 < (m:ℝ) := by positivity
  have hL₀ : 4 ≤ L := (by norm_num : (4:ℝ) ≤ 2^2).trans
    ((pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ 6400)).trans hL)
  have hL₁ : 0 < L := lt_of_lt_of_le (by norm_num) hL₀
  have h : (2^200*((m:ℝ)+1)*(m:ℝ)^2)^2 ≤ L := by
    refine le_trans ?_ hc
    calc
      _ ≤ (2^200*((m:ℝ)+1)*((m:ℝ)+1)^2)^2 := by gcongr; linarith
      _ = _ := by ring
  have hs : L ≤ (span L m)^2 := by
    have he : span L m = L / (2^200*((m:ℝ)+1)*(m:ℝ)^2) := by
      rw [span,windowScale]
      field_simp
    rw [he,div_pow,le_div_iff₀ (by positivity),sq L]
    exact mul_le_mul_of_nonneg_left h hL₁.le
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold span windowScale; positivity)
    exact (by norm_num : (2:ℝ)^2 ≤ 4).trans (hL₀.trans hs)
  apply hd.trans
  apply (pow_le_pow_left₀ hL₁.le hs _).trans
  exact pow_le_pow_right₀ (le_trans (by norm_num) (hL₀.trans hs))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))

theorem span_fee (hL : 0 < L) (hs : 2 ≤ windowScale L m) (d : ℕ) :
    (∑ n ∈ range d, (2*(m:ℝ)+3) * Fire.fee L (span L m) (n+1)) ≤
      (1/(m:ℝ))^2 * ((2:ℝ)^160)⁻¹ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_sum_fee hL m hs d) (sq_nonneg _))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by rw [Fire.fee,span,Fire.fee]; ring)

theorem gap (hm : 1 ≤ m) : 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1 :=
  ⟨by positivity,div_le_self zero_le_one (by exact_mod_cast hm)⟩

end LogRank.Square.Fast.Brook.Rill
