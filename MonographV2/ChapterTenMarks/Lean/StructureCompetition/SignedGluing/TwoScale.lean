module

public import StructureCompetition.SignedGluing.RateConversion

/-!
# One comparison constant for all three distances

SIGNED-GLUING.md §3. Keep the factor three from solving at the
fixed positions −1 and +1. None of the constants depends on the
relative separation of the prescribed endpoint residues.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def Comparable (K x y : ℝ) := x ≤ K*y ∧ y ≤ K*x

def sharpFactor (I J C : ℝ) :=
  max (max I ((3*J*C)^2+3*J*C)) (max (3*J) (6*C*I))

variable {I J C : ℝ}

theorem sharpFactor_one (hI : 1 ≤ I) (J C : ℝ) : 1 ≤ sharpFactor I J C :=
  hI.trans ((le_max_left ..).trans (le_max_left ..))

theorem two_scale {a θ r e b j : ℝ} (ha : |a|+θ = 1) (hθ : 0 ≤ θ) (hr : 0 < r)
    (hI : 1 ≤ I) (hJ : 1 ≤ J) (hC : 0 < C)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hi : e ≤ I*(θ*r^2)) (hl : θ*r ≤ J*j)
    (hp : j ≤ 3*b) (hu : b ≤ C*rate (a*r^2) e) :
    let K := sharpFactor I J C
    Comparable K e (θ*r^2) ∧ Comparable K b (θ*r) ∧ Comparable K j (θ*r) := by
  let K := sharpFactor I J C
  have pi := zero_le_one.trans hI
  have pj := zero_le_one.trans hJ
  have h₁ : θ*r ≤ (3*J)*b := by
    linarith only [hl,mul_le_mul_of_nonneg_left hp pj]
  have h₂ : θ*r ≤ (3*J*C)*rate (a*r^2) e := by
    rw [mul_assoc (3*J)]
    exact h₁.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have h₃ := convert_lower ha hθ hr (by positivity) he h₂
  have h₄ := hu.trans (mul_le_mul_of_nonneg_left (convert_upper ha hθ hr hI he hi) hC.le)
  have h₅ : b ≤ 6*C*I*(θ*r) := by
    linarith only [h₄,show 0 ≤ C*I*(θ*r) by positivity]
  have h₆ : j ≤ 6*C*I*(θ*r) := by linarith only [h₄,hp]
  have low : 3*J ≤ K := (le_max_left ..).trans (le_max_right ..)
  have top : 6*C*I ≤ K := (le_max_right ..).trans (le_max_right ..)
  have mul := mul_le_mul_of_nonneg_right top (mul_nonneg hθ hr.le)
  exact ⟨⟨hi.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..))
      (by positivity)),h₃.trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_left ..)) he)⟩,
    ⟨h₅.trans mul,h₁.trans (mul_le_mul_of_nonneg_right low hb)⟩,
    ⟨h₆.trans mul,hl.trans (mul_le_mul_of_nonneg_right (by linarith only [low,hJ] : J ≤ K) hj)⟩⟩

end
end StructureCompetition.SignedGluing
