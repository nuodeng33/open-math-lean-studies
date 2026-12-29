module

public import LogRank.RootPriceCoordinates

/-! A dual test for the loss from allowing a correction at each individual input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}

def price (a : I → ℝ) (P : Matrix I U ℝ) (t : ℝ) (z v : I → ℝ) :=
  let D := imageVec a P z - imageVec a P v
  t⁻¹ * (D ⬝ᵥ D) + ∑ i, a i * v i ^ 2

/-- A quadratic lower bound valid before minimizing over the correction. -/
theorem dual (ha : ∀ i, 0 ≤ a i) (ht : 0 < t) (P : Matrix I U ℝ)
    (z v : I → ℝ) (u : U → ℝ) (s : ℝ) :
    2*s*(u ⬝ᵥ imageVec a P z) ≤ price a P t z v +
      s^2 * (t*(u ⬝ᵥ u) + ∑ i, a i * (u ⬝ᵥ P i)^2) := by
  have hs (d : U → ℝ) :
      2*s*(u ⬝ᵥ d) ≤ t⁻¹*(d ⬝ᵥ d)+s^2*(t*(u ⬝ᵥ u)) := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne']
    linarith only [sq_nonneg (d k-s*t*u k)]
  have hu : 2*s*(u ⬝ᵥ imageVec a P v) ≤ (∑ i, a i * v i ^ 2) +
      s^2 * ∑ i, a i * (u ⬝ᵥ P i)^2 := by
    rw [dotProduct_comm u,image_dot,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [dotProduct_comm (P i)]
    linarith only [mul_nonneg (ha i) (sq_nonneg (v i-s*(u ⬝ᵥ P i)))]
  specialize hs (imageVec a P z - imageVec a P v)
  rw [dotProduct_sub] at hs
  dsimp only [price]
  linarith only [hu,hs]

def cost (a : I → ℝ) (P : Matrix I U ℝ) (t : ℝ) (b v : Matrix Y I ℝ) :=
  mean fun y => price a P t (b y) (v y)

theorem Aligned.test (h : Aligned a b) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (P : Matrix I U ℝ) (v : Matrix Y I ℝ) (s : ℝ) :
    2*s*energy a P ≤ cost a P t b v + s^2*(t*RootPrice.first a P + RootPrice.second a P) := by
  rw [← h.target P,cost,← h.first P,← h.second P,← times,← times,← plus,← times,← plus]
  exact PairLaw.mono fun y => dual ha ht P (b y) (v y) _ s

end LogRank.RootPrice
