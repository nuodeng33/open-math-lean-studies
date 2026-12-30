module

public import LogRank.VineyardTensor
public import LogRank.SquareSlotMass

/-! A response estimate for an arbitrary local Gram envelope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]

/-- A Frobenius bound on the row Gram matrix controls the energy of every response. -/
theorem gram_response {H : Matrix X J ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hg : Angle.mass (H * Hᵀ) ≤ p^2) : Cost H p := by
  have h : Cost Hᵀ p := by
    intro v
    apply le_of_sq_le_sq _ (mul_nonneg hp (en_nn v))
    rw [en,adjoint Hᵀ,transpose_transpose,mulVec_mulVec]
    have hc : (((H * Hᵀ) *ᵥ v) ⬝ᵥ v)^2 ≤ en ((H * Hᵀ) *ᵥ v) * en v := Angle.cs _ _
    apply hc.trans
    rw [mul_pow,sq (en v),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mass_cost _).weaken hg v) (en_nn v)
  simpa only [transpose_transpose] using h.transp hp

omit [Fintype X] in
theorem local_response {H : Matrix X J ℝ} {G : X → X → ℝ}
    (S : Finset X) (u : J → ℝ) (h : ∀ x y, |(H * Hᵀ) x y| ≤ G x y)
    {p : ℝ} (hp : 0 ≤ p)
    (hg : ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2 ≤ p^2 * (S.card:ℝ)^2) :
    ∑ x ∈ S, ((H *ᵥ u) x)^2 ≤ p * S.card * en u := by
  let A : Matrix ↥S J ℝ := Matrix.of fun x j => H x.val j
  have hc : Angle.mass (A * Aᵀ) ≤ (p * (S.card:ℝ))^2 := by
    rw [Angle.mass_sum,mul_pow]
    refine le_trans ?_ hg
    rw [← Finset.sum_attach S]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_attach S]
    refine sum_le_sum fun y _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x.val y.val) 2
  have ha := gram_response (mul_nonneg hp (by positivity)) hc u
  rw [en_sum (A *ᵥ u)] at ha
  rw [← Finset.sum_attach S]
  exact ha

end LogRank.Vineyard
