module

public import LogRank.DoubleStrongRecoveryMeasure

/-! Enlarging by the short length suffices for quadratic damping of that band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.LinearRecovery

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge watched_measure)
variable {X Z : Type} [Fintype Z] {d D k G : ℕ} {w : Z → ℕ} {a ε L ξ : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem scale_bounds (hk : 1 ≤ k) (hl : 2*(k:ℝ) ≤ L)
    (ht : (2*(k:ℝ)/L)^k ≤ ε) :
    1 ≤ (2*(k:ℝ)) ∧ 2*(k:ℝ) ≤ (2*(k:ℝ))*L ∧
      (2*(k:ℝ)/((2*(k:ℝ))*L))^k ≤ ε := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := (show (1:ℝ) ≤ 2*k by linarith only [hk'])
  have hL : 0 < L := by linarith only [hk',hl]
  have hle := le_mul_of_one_le_left hL.le hc
  exact ⟨hc,hl.trans hle,(pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hL hle) k).trans ht⟩

theorem band_damping (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) :
    let p := damp Z d ((2*(k:ℝ)) * L) *ᵥ f
    en (dilate (((2*k:ℕ):ℝ)^2) (truncate h (lowBand k p))) ≤ 1 := by
  intro p
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := by linarith only [hk',hl]
  have hh : ((2*k:ℕ):ℝ)^2 ≤ (2*(k:ℝ))*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,sq]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  exact (truncate_en (dilate (((2*k:ℕ):ℝ)^2) (lowBand k p)) h).trans
    ((lowBand_grade _ _ _).trans (damp_grade hf (by positivity) hh (by positivity)))

end LogRank.Grade.LinearRecovery
