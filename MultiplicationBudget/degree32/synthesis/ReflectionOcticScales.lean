import Mathlib.Tactic

namespace MF25.ReflectionOcticScales

/-- First scale, with positive valuation of V. -/
theorem first_scale (ξ ℓ μ ν : ℤ) (hξ : 0 < ξ) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hν : 0 < ν) :
    let d := min (2 * ν) (6 * ξ)
    let w := ℓ + 3 * ξ
    let σ := min μ d
    let h := fun z : ℤ => w + min (2 * z) (4 * ξ)
    5 * ξ + ℓ ≥ σ + min ν (h σ) →
    (μ ≥ d ∨ ν ≥ h μ) →
    (μ < d ∧ 3 * μ ≤ 2 * ξ ∧ ν ≥ w + 2 * μ) ∨
    (μ ≥ d ∧ ν < h σ ∧ d + ν ≤ 5 * ξ + ℓ ∧
      ((ν ≤ 3 * ξ ∧ 3 * ν ≤ 5 * ξ + ℓ) ∨
       (ν ≥ 3 * ξ ∧ ν ≤ ℓ - ξ ∧ ℓ ≥ 4 * ξ))) := by
  intro d w σ h hbound hbranch
  dsimp [h, σ, w, d] at hbound hbranch ⊢
  by_cases hm : μ < min (2 * ν) (6 * ξ)
  · left
    omega
  · right
    omega

/-- Second scale, allowing arbitrary integer valuation of V. -/
theorem second_scale (ξ ℓ μ ν : ℤ) (hξ : 0 < ξ) (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    let d := ℓ + 6 * ξ
    let w := 3 * ξ
    let σ := min μ d
    let h := fun z : ℤ => w + min (2 * z) (4 * ξ)
    5 * ξ + ℓ ≥ σ + min ν (h σ) →
    (μ ≥ d ∨ ν ≥ h μ) →
    (μ < d ∧ ν ≥ h μ ∧
      ((μ ≤ 2 * ξ ∧ 3 * μ ≤ ℓ + 2 * ξ) ∨
       (μ > 2 * ξ ∧ μ ≤ ℓ - 2 * ξ ∧ ℓ > 4 * ξ))) ∨
    (μ ≥ d ∧ ν < h σ ∧ ν ≤ -ξ) := by
  intro d w σ h hbound hbranch
  dsimp [h, σ, w, d] at hbound hbranch ⊢
  by_cases hm : μ < ℓ + 6 * ξ
  · left
    omega
  · right
    omega

#print axioms first_scale
#print axioms second_scale

end MF25.ReflectionOcticScales
