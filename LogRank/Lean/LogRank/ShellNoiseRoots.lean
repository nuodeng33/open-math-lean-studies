module

public import LogRank.ShellWeightMoment
public import LogRank.BalancedFactors

/-! Compare a rectangular inner product with the affinity of the two left Gram
matrices. The comparison allows zero singular values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Matrix Angle Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

private theorem half_factor (U : Matrix X I ℝ) {B : Matrix X X ℝ}
    (hb : B.PosSemidef) (hs : B * B = U * Uᵀ) :
    ∃ (D : Matrix X X ℝ) (W : Matrix X I ℝ),
      Dᵀ = D ∧ D * D = B ∧ D * W = U ∧ W * Wᵀ = B := by
  obtain ⟨D, hd, he⟩ := root_exists hb
  obtain ⟨R, hr, hk, hc⟩ := inverse_range hd
  have h₁ : B * R = D := by rw [← he, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hk]
  have h₂ : R * B = D := by rw [← he, ← Matrix.mul_assoc, ← hc, hk]
  have h₃ : B * (R * R) * B = B := by
    rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, he]
  refine ⟨D, R * U, sym hd, he, ?_, ?_⟩
  · have hu := left_on_range hs.symm h₃
    rw [← Matrix.mul_assoc B, h₁, Matrix.mul_assoc] at hu
    exact hu
  rw [transpose_mul, hr, Matrix.mul_assoc, ← Matrix.mul_assoc U, ← hs,
    Matrix.mul_assoc B B, h₁, ← Matrix.mul_assoc, h₂, he]

private theorem cross_gram (U V : Matrix X I ℝ) :
    mass (U * Vᵀ) = (Uᵀ * U * (Vᵀ * V)).trace := by
  rw [mass, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᵀ * U)]

private theorem mass_gram (W : Matrix X I ℝ) :
    mass (Wᵀ * W) = mass (W * Wᵀ) := by
  rw [cross_gram W W, mass, transpose_mul, transpose_transpose]

private theorem cross_bound (W Z : Matrix X I ℝ) :
    mass (W * Zᵀ) ≤ √(mass (W * Wᵀ) * mass (Z * Zᵀ)) := by
  apply le_sqrt_of_sq_le
  have h := trace_cauchy (Wᵀ * W) (Zᵀ * Z)
  rw [transpose_mul, transpose_transpose, mass_gram, mass_gram] at h
  rwa [cross_gram]

theorem affinity_cauchy (U V : Matrix X I ℝ) {B C : Matrix X X ℝ}
    (hb : B.PosSemidef) (hs : B * B = U * Uᵀ)
    (hc : C.PosSemidef) (ht : C * C = V * Vᵀ) :
    (V * Uᵀ).trace^2 ≤ (C * B).trace * √(mass U * mass V) := by
  obtain ⟨D, W, hd, hd', hu, hw⟩ := half_factor U hb hs
  obtain ⟨E, Z, he, he', hv, hz⟩ := half_factor V hc ht
  have h := trace_cauchy (D * E) (W * Zᵀ)
  have hx : (D * E * (W * Zᵀ)ᵀ).trace = (V * Uᵀ).trace := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc E,
      hv, trace_mul_comm D, Matrix.mul_assoc, ← hd, ← transpose_mul, hu]
  have hm : mass (D * E) = (C * B).trace := by
    rw [mass, transpose_mul, he, hd, Matrix.mul_assoc, ← Matrix.mul_assoc E, he',
      trace_mul_comm D, Matrix.mul_assoc, hd']
  have hy := cross_bound W Z
  have hmB : mass B = mass U := by rw [mass, sym hb, hs, mass]
  have hmC : mass C = mass V := by rw [mass, sym hc, ht, mass]
  rw [hw, hz, hmB, hmC] at hy
  rw [hx, hm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hy (trace_mixed hc hb))

theorem affinity_dominate (U V : Matrix X I ℝ) {B C : Matrix X X ℝ}
    (hb : B.PosSemidef) (hs : B * B = U * Uᵀ)
    (hc : C.PosSemidef) (ht : (C * C - V * Vᵀ).PosSemidef) :
    (V * Uᵀ).trace^2 ≤ (C * B).trace * √(mass U * mass V) := by
  have hv : (V * Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V
  obtain ⟨R, hr, he⟩ := root_exists hv
  have hu := sqrt_order hr hc (by rwa [he])
  have hx := trace_mixed hu hb
  rw [Matrix.sub_mul, trace_sub] at hx
  exact (affinity_cauchy U V hb hs hr he).trans
    (mul_le_mul_of_nonneg_right (sub_nonneg.mp hx) (sqrt_nonneg _))

end LogRank.Shell
