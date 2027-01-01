module

public import LogRank.VolumePermute
public import LogRank.PolarTest
public import LogRank.SymmetricPrediction
public import LogRank.CanopySelect
public import LogRank.VolumeAccess

/-! A trace norm estimate for the difference of two measured radii. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


variable [Fintype X] [Fintype Y] [Fintype H] [Fintype J] [Fintype Z]

theorem nuclear_scale (M : Matrix X Y ℝ) (hc : 0 < c) :
    nuclear (c • M) = c * nuclear M := by
  refine le_antisymm (nuclear_smul M hc.le) ?_
  have h := nuclear_smul (c • M) (inv_nonneg.mpr hc.le)
  rw [inv_smul_smul₀ hc.ne',le_inv_mul_iff₀ hc] at h
  exact h

theorem roots (P Q : Matrix X H ℝ) :
    √(mass P) - √(mass Q) ≤ √(mass (P-Q)) := by
  have hp := mass_nn P
  have hq := mass_nn Q
  have hh : (P * Qᵀ).trace ≤ √(mass P) * √(mass Q) := by
    rw [← Real.sqrt_mul hp]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (trace_cauchy P Q))
  apply le_trans (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [mass_diff]
  nlinarith only [hh,Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem short_left (D : Matrix J H ℝ) (hD : Moment.Contractive D) (M : Matrix H X ℝ) :
    mass (D*M) ≤ mass M := by
  rw [mass_cols,mass_cols]
  exact sum_le_sum fun i _ => hD (M.col i)

end LogRank.Equinox
