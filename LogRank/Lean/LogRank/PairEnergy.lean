module

public import LogRank.ShrinkCovariance

/-! The compression cost on a pair of independent sample columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


open scoped Kronecker

def pair (v : I → ℝ) (w : J → ℝ) (i : I × J) := v i.1 * w i.2

theorem en_pair (v : I → ℝ) (w : J → ℝ) : en (pair v w) = en v * en w := by
  simp only [en_sum,Fintype.sum_prod_type,pair,mul_pow,Finset.sum_mul_sum]

omit [Fintype X] [Fintype Y] in
theorem apply_pair (A : Matrix X I ℝ) (B : Matrix Y J ℝ) (v : I → ℝ) (w : J → ℝ) :
    (A ⊗ₖ B) *ᵥ pair v w = pair (A *ᵥ v) (B *ᵥ w) := by
  funext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,pair,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _ => by ring

theorem pair_loss (h : short P) (v : I → ℝ) (hv : en v = 1) :
    en (pair v v - (P ⊗ₖ P) *ᵥ pair v v) ≤ 4 * en (v - P *ᵥ v) := by
  rw [apply_pair]
  apply le_trans (en_tri _ (pair (P *ᵥ v) v) _)
  rw [show pair v v - pair (P *ᵥ v) v = pair (v - P *ᵥ v) v from
    funext fun i => (sub_mul _ _ _).symm,
    show pair (P *ᵥ v) v - pair (P *ᵥ v) (P *ᵥ v) = pair (P *ᵥ v) (v - P *ᵥ v) from
      funext fun i => (mul_sub _ _ _).symm,en_pair,en_pair,hv]
  have h₁ : en (P *ᵥ v) ≤ 1 := (h v).trans_eq hv
  linarith only [mul_le_mul_of_nonneg_right h₁ (en_nn (v - P *ᵥ v))]

def plane (v : I × J → ℝ) : Matrix I J ℝ := Matrix.of fun i j => v (i,j)

theorem plane_cost (v : I × J → ℝ) : mass (plane v) = en v := by
  simp only [mass_sum,en_sum,Fintype.sum_prod_type,plane,of_apply]

omit [Fintype X] [Fintype Y] in
theorem test_plane (A : Matrix I X ℝ) (B : Matrix J Y ℝ) (v : I × J → ℝ) :
    plane ((A ⊗ₖ B)ᵀ *ᵥ v) = ((plane v * B)ᵀ * A)ᵀ := by
  ext i j
  simp only [plane,of_apply,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    transpose_apply,kronecker_apply]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  exact sum_congr rfl fun y _ => by ring

theorem Shrink.product (h : Shrink M t P) (v : I × I → ℝ) :
    t^2 * en ((P ⊗ₖ P)ᵀ *ᵥ v) ≤ en ((M ⊗ₖ M)ᵀ *ᵥ v) := by
  rw [← plane_cost,← plane_cost ((M ⊗ₖ M)ᵀ *ᵥ v),test_plane,test_plane,
    mass_trans,mass_trans ((_ᵀ * M)),sq,mul_assoc]
  have hm := h.left_mass ((plane v * P)ᵀ)
  apply le_trans (mul_le_mul_of_nonneg_left hm h.pos.le)
  rw [← mass_trans ((plane v * P)ᵀ * M),← mass_trans ((plane v * M)ᵀ * M),
    transpose_mul _ M,transpose_transpose,transpose_mul _ M,transpose_transpose]
  simpa only [Matrix.mul_assoc] using h.left_mass (Mᵀ * plane v)

theorem Shrink.pair_charge (h : Shrink M t P) (L : Matrix Z (I × I) ℝ) :
    t^2 * mass (L * (P ⊗ₖ P)) ≤ mass (L * (M ⊗ₖ M)) := by
  rw [mass_rows,mass_rows,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hx := h.product (L i)
  rw [mulVec_transpose,mulVec_transpose] at hx
  exact hx

end LogRank.Compression
