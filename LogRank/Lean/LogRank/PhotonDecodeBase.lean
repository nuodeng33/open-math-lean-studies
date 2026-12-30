module

public import LogRank.SymmetricPrediction

/-! An orthogonal test for membership in a column space, with a
quantitative estimate from any one column combination. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {a : ℝ}

theorem column_test (M : Matrix I J ℝ) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧
      (∀ w, (∀ v, (M *ᵥ v) ⬝ᵥ w = 0) → P *ᵥ w = 0) ∧
      (∀ w v, ((M *ᵥ v) ⬝ᵥ w)^2 ≤
        ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) * (w ⬝ᵥ P *ᵥ w)) := by
  obtain ⟨D, hs, hm⟩ := Angle.projection M
  have hp : M * D * (M * D) = M * D := by rw [← Matrix.mul_assoc, hm]
  have hn (w : I → ℝ) :
      ((M * D) *ᵥ w) ⬝ᵥ ((M * D) *ᵥ w) = w ⬝ᵥ (M * D) *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hp, dotProduct_comm]
  refine ⟨M * D, hs, hp, ?_, ?_⟩
  · intro w hw
    have h := hw (D *ᵥ w)
    rw [mulVec_mulVec, dotProduct_comm] at h
    exact dotProduct_self_eq_zero.mp ((hn w).trans h)
  · intro w v
    have ht : (M *ᵥ v) ⬝ᵥ ((M * D) *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hm]
    have h := Angle.cs (M *ᵥ v) ((M * D) *ᵥ w)
    rwa [ht, hn] at h

theorem decode_scales (ha : 0 < a) :
    ∃ α β : ℝ, α^2 + β^2 = 1 ∧ β^2 + α^2 * a = Real.sqrt a ∧
      (2 * α * β)^2 = 4 / (1 + Real.sqrt a)^2 * Real.sqrt a := by
  have hp := Real.sqrt_pos.mpr ha
  have h1 : 0 < 1 + Real.sqrt a := by positivity
  refine ⟨Real.sqrt (1 / (1 + Real.sqrt a)),
    Real.sqrt (Real.sqrt a / (1 + Real.sqrt a)), ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    nlinarith only [Real.sq_sqrt ha.le]
  · field_simp
    norm_num

end LogRank.Photon
