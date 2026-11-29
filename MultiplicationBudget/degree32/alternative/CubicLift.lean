import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Degree32CubicLift
open Matrix
open scoped Matrix

def moment (x : ℝ) : Fin 3 → ℝ := ![x,x^2,x^3]
def cubic (a b c d x : ℝ) := a + b*x + c*x^2 + d*x^3

/-- Interpolation of an at-most-cubic residual at 0,1,2,3; these are the
coefficients used by the exact five-coordinate computation. -/
theorem interpolate (a b c d : ℝ) :
    let y₀ := cubic a b c d 0
    let y₁ := cubic a b c d 1
    let y₂ := cubic a b c d 2
    let y₃ := cubic a b c d 3
    let d' := (y₃ - 3*y₂ + 3*y₁ - y₀)/6
    let c' := (y₂ - 2*y₁ + y₀)/2 - 3*d'
    d' = d ∧ c' = c ∧ y₁-y₀-c'-d' = b ∧ y₀ = a := by
  dsimp [cubic]
  exact ⟨by ring, by ring, by ring, by ring⟩

noncomputable def recover (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) := a⁻¹ *ᵥ b

/-- Once three cubic rows have invertible coefficient matrix on the
first three moments, a single real cubic unknown is removed exactly.
The other three rows are represented by the predicate R. -/
theorem eliminate (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (ha : IsUnit a.det) (R : ℝ → Prop) :
    (∃ x : ℝ, a *ᵥ moment x = b ∧ R x) ↔
    recover a b 1 = (recover a b 0)^2 ∧
    recover a b 2 = (recover a b 0)^3 ∧ R (recover a b 0) := by
  have alg : a *ᵥ recover a b = b := by
    rw [recover, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ha, Matrix.one_mulVec]
  constructor
  · rintro ⟨x, h, hR⟩
    have e : recover a b = moment x := by
      rw [recover, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec]
    rw [e]
    exact ⟨rfl,rfl,hR⟩
  · rintro ⟨h₁,h₂,hR⟩
    have e : moment (recover a b 0) = recover a b := by
      funext i
      fin_cases i
      · rfl
      · exact h₁.symm
      · exact h₂.symm
    exact ⟨_, by rwa [e], hR⟩

#print axioms interpolate
#print axioms eliminate
end Degree32CubicLift
