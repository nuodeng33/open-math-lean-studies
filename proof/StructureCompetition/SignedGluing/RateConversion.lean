module

public import StructureCompetition.SignedGluing.ExampleLower

/-!
# Converting the two uniform costs in both directions

SIGNED-GLUING.md §3. Set |a|+θ=1. The identity θr²=θ²r²+|a|θr²
combines the square-root and linear lower bounds without separating cases.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {a θ r K e : ℝ}

theorem rate_product (η : ℝ) (he : 0 ≤ e) :
    rate η e * √(max |η| e) = e := by
  rcases he.eq_or_lt with rfl|h
  · rw [rate_zero,zero_mul]
  exact div_mul_cancel₀ e (Real.sqrt_pos.mpr (lt_max_of_lt_right h)).ne'

theorem convert_upper (ha : |a|+θ = 1) (hθ : 0 ≤ θ) (hr : 0 < r)
    (hk : 1 ≤ K) (he : 0 ≤ e) (hu : e ≤ K*(θ*r^2)) :
    rate (a*r^2) e ≤ 2*K*(θ*r) := by
  have hm : r/2 ≤ √(max |a*r^2| (K*(θ*r^2))) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_mul,abs_sq]
    have h₁ := le_max_left (|a| * r^2) (K*(θ*r^2))
    have h₂ := (le_mul_of_one_le_left (by positivity : 0 ≤ θ*r^2) hk).trans
      (le_max_right (|a| * r^2) _)
    linarith only [h₁,h₂,congrArg (fun z : ℝ => z*r^2) ha,sq_nonneg r]
  apply (rate_mono _ he hu).trans
  rw [rate,div_le_iff₀ ((by positivity : 0 < r/2).trans_le hm)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm
    (by have := zero_le_one.trans hk;positivity : 0 ≤ 2*K*(θ*r)))
  exact le_of_eq (by ring)

theorem convert_lower (ha : |a|+θ = 1) (hθ : 0 ≤ θ) (hr : 0 < r)
    (hk : 0 ≤ K) (he : 0 ≤ e) (hu : θ*r ≤ K*rate (a*r^2) e) :
    θ*r^2 ≤ (K^2+K)*e := by
  have hm : |a| * r ≤ √(max |a*r^2| e) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ (le_max_left _ _)
    rw [abs_mul,abs_sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      have := abs_nonneg a
      nlinarith only [this,mul_nonneg this hθ,congrArg (fun z : ℝ => |a| * z) ha]) (sq_nonneg _)
  have h₁ := mul_le_mul hu hm (by positivity) (mul_nonneg hk (rate_nonneg _ he))
  rw [mul_assoc K,rate_product _ he] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) (hu.trans
    (mul_le_mul_of_nonneg_left (rate_le_sqrt _ he) hk)) 2
  rw [mul_pow K,Real.sq_sqrt he] at h₂
  linarith only [h₁,h₂,congrArg (fun z : ℝ => θ*r^2*z) ha]

end
end StructureCompetition.SignedGluing
