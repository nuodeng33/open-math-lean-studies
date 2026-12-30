module

public import LogRank.ArcBandSpectral

/-! Squared cost under ordinary and orthogonal block sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Matrix Jet Compression PairBand
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {A B : Matrix I J ℝ} {a b : ℝ}

theorem cost_add_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Cost A (a^2)) (hB : Cost B (b^2)) :
    Cost (A+B) ((a+b)^2) := by
  intro x
  have hu := hA x
  have hv := hB x
  have h : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ a*b*en x := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg ha hb) (en_nn x))
    apply (Angle.cs _ _).trans
    exact (mul_le_mul hu hv (en_nn _) (mul_nonneg (sq_nonneg _) (en_nn _))).trans_eq (by ring)
  rw [add_mulVec]
  simp only [en,add_dotProduct,dotProduct_add,dotProduct_comm (B *ᵥ x) (A *ᵥ x)] at hu hv h ⊢
  linarith only [hu,hv,h]

theorem cost_blocks (hp : Ortho P) (hq : Ortho Q)
    (hA : Cost A a) (hB : Cost B a)
    (hP : P*A = A) (hP' : P*B = 0) (hQ : A*Q = A) (hQ' : B*Q = 0) :
    Cost (A+B) a := by
  intro x
  have hu := hA (Q *ᵥ x)
  have hv := hB ((1-Q) *ᵥ x)
  rw [mulVec_mulVec,hQ] at hu
  rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hQ',sub_zero] at hv
  have hs : en ((1-Q) *ᵥ x) + en (Q *ᵥ x) = en x := hq.split x
  have he : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
    have h := hp.inner (A *ᵥ x) (B *ᵥ x)
    rw [mulVec_mulVec,hP',zero_mulVec,dotProduct_zero,mulVec_mulVec,hP] at h
    exact h.symm
  rw [add_mulVec,en,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (B *ᵥ x) (A *ᵥ x),he,add_zero,zero_add,← en,← en,add_comm]
  exact (add_le_add hv hu).trans_eq (by rw [← mul_add,hs])

theorem cost_sandwich (hp : Ortho P) (hq : Ortho Q)
    (ha : 0 ≤ a) (hA : Cost A a) : Cost (P*A*Q) a := by
  have h := ((cost_one hp.short).comp hA zero_le_one).comp (cost_one hq.short)
    (mul_nonneg zero_le_one ha)
  rwa [one_mul,mul_one] at h

end LogRank.Square.Fast.Arc
