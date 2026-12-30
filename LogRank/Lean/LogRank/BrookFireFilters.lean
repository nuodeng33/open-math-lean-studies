module

public import LogRank.BrookFireSplit
public import LogRank.BrookFireBudget

/-! Elementary bounds for each of the two input and output filters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {b g a : I → ℝ}

omit [Fintype I] in
theorem above_bound (A : ℝ) (g : I → ℝ) (ha : ∀ i, |a i| ≤ 1) (i : I) :
    |above A g a i| ≤ 1 := by
  rw [above]
  split
  · simp
  exact ha i

omit [Fintype I] in
theorem below_bound (A : ℝ) (g : I → ℝ) (ha : ∀ i, |a i| ≤ 1) (i : I) :
    |below A g a i| ≤ 1 := by
  rw [below]
  split
  · exact ha i
  simp

omit [Fintype I] in
theorem heavy_bound (d : ℕ) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 2) (i : I) :
    (heavy d b (fun i => √(b i)) i)^2 ≤ 2 := by
  rw [heavy]
  split
  · rw [Real.sq_sqrt (hb _)]
    exact hu _
  norm_num

omit [Fintype I] in
theorem light_bound (hd : 0 < d) (hb : ∀ i, 0 ≤ b i) (i : I) :
    (light d b (fun i => √(b i)) i)^2 ≤ (d:ℝ)⁻¹ := by
  rw [light]
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  next h =>
    rw [Real.sq_sqrt (hb _),← one_div,le_div_iff₀ (by positivity)]
    exact le_of_not_gt h

omit [Fintype I] in
theorem nozzle_bound {v : I → ℝ} (hv : ∀ i, 1/2 ≤ v i)
    {L : ℝ} (hd : 0 < d) (hL : 0 < L) (i : I) :
    (nozzle (√(d:ℝ)*L) v i)^2 ≤ rate d L := by
  have hp : 0 < v i := by linarith only [hv i]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [nozzle,inv_pow,mul_pow,mul_pow,Real.sq_sqrt hd'.le,rate]
  field_simp
  nlinarith only [hv i]

end Fire
end LogRank.Square.Fast.Brook
