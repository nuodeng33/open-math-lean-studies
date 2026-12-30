module

public import LogRank.VineyardLocalMoment
public import LogRank.VineyardLocalResponse

/-! First-moment alternative to the local squared Gram estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r δ θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

private theorem abs_bilinear_le (a v w : ℝ) :
    a * v * w ≤ (|a| * v^2 + |a| * w^2)/2 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_assoc,← mul_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith only [sq_nonneg (|v| - |w|),sq_abs v,sq_abs w]

/-- Schur's bound uses the first moment of each column of the Gram matrix. -/
theorem gram_response_mean {H : Matrix X J ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hg : ∀ y, ∑ x, |(H * Hᵀ) x y| ≤ p) : Cost H p := by
  have h : Cost Hᵀ p := by
    intro v
    let K := H * Hᵀ
    have hk (x y : X) : K x y = K y x := dotProduct_comm (H x) (H y)
    have hm : (∑ x, ∑ y, |K x y| * (v y)^2) ≤ p * en v := by
      rw [sum_comm,en_sum,Finset.mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hg y) (sq_nonneg _)
    rw [en,adjoint Hᵀ,transpose_transpose,mulVec_mulVec]
    calc
      _ = ∑ x, ∑ y, K x y * v y * v x := by
        simp only [K,mulVec,dotProduct,Finset.sum_mul]
      _ ≤ ∑ x, ∑ y, (|K x y| * v y^2 + |K y x| * v x^2)/2 := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [hk y x]
        exact abs_bilinear_le _ _ _
      _ ≤ p * en v := by
        simp only [← sum_div,sum_add_distrib]
        have hs : (∑ x, ∑ y, |K y x| * (v x)^2) ≤ p * en v := by
          rw [sum_comm]
          exact hm
        linarith only [hm,hs]
  simpa only [transpose_transpose] using h.transp hp

omit [Fintype X] in
theorem local_response_mean {H : Matrix X J ℝ} {G : X → X → ℝ}
    (S : Finset X) (u : J → ℝ) (h : ∀ x y, |(H * Hᵀ) x y| ≤ G x y)
    {p : ℝ} (hp : 0 ≤ p) (hg : ∀ y ∈ S, ∑ x ∈ S, G x y ≤ p * S.card) :
    ∑ x ∈ S, ((H *ᵥ u) x)^2 ≤ p * S.card * en u := by
  let A : Matrix ↥S J ℝ := Matrix.of fun x j => H x.val j
  have hc (y : ↥S) : (∑ x, |(A * Aᵀ) x y|) ≤ p * S.card := by
    refine le_trans ?_ (hg y.val y.property)
    rw [← Finset.sum_attach S]
    exact sum_le_sum fun x _ => h x.val y.val
  have ha := gram_response_mean (mul_nonneg hp (by positivity)) hc u
  rw [en_sum (A *ᵥ u)] at ha
  rw [← Finset.sum_attach S]
  exact ha

/-- No covariance assumption is needed on a sufficiently large row set. -/
theorem local_tensor (S : Finset X) (u : Joint I J D → ℝ)
    (hS : (Fintype.card X : ℝ) ≤ 8*r*S.card)
    (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1) (hd : δ ≤ θ^(2*D+2)/(64*r))
    (hz : ∀ x, en (z x) ≤ 1) (hb : ∀ n x, en (B n x) ≤ 1)
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) :
    ∑ x ∈ S, ((tensor D θ z B *ᵥ u) x)^2 ≤ (9/8:ℝ)*θ^2*S.card * en u := by
  exact local_response_mean (G := envelope D θ z) S u (tensor_dom hb) (by positivity)
    (fun y _ => local_mean_column S hS hr ht ht' hd hz ha y)

end LogRank.Vineyard
