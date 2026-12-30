module

public import LogRank.HaloCubeTrace
public import LogRank.PhotonFilterMix

/-! Pull a test back through a contraction and give the discarded part
a scalar value. Both quadratic terms decrease in the required direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def pull (R : Matrix J I ℝ) (H : Matrix J J ℝ) (b : ℝ) : Matrix I I ℝ :=
  b • (1 : Matrix I I ℝ) + Rᵀ * (H - b • (1 : Matrix J J ℝ)) * R

omit [Fintype I] in
theorem pull_transpose (R : Matrix J I ℝ) (H : Matrix J J ℝ) (b : ℝ) :
    (pull R H b)ᵀ = pull R Hᵀ b := by
  simp only [pull, transpose_add, transpose_smul, transpose_one, transpose_mul,
    transpose_transpose, transpose_sub, Matrix.mul_assoc]

private theorem pull_vec (R : Matrix J I ℝ) (H : Matrix J J ℝ) (b : ℝ)
    (x : I → ℝ) :
    pull R H b *ᵥ x = b • x + Rᵀ *ᵥ (H *ᵥ R *ᵥ x - b • (R *ᵥ x)) := by
  rw [pull, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]

theorem pull_linear (R : Matrix J I ℝ) (H : Matrix J J ℝ) (b : ℝ) (x : I → ℝ) :
    x ⬝ᵥ pull R H b *ᵥ x =
    (R *ᵥ x) ⬝ᵥ H *ᵥ R *ᵥ x + (x ⬝ᵥ x - (R *ᵥ x) ⬝ᵥ (R *ᵥ x))*b := by
  rw [pull_vec, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

theorem pull_square {R : Matrix J I ℝ} (hr : Halo.bounded R 1)
    (H : Matrix J J ℝ) (b : ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((pull R H b)ᵀ * pull R H b) *ᵥ x ≤
    (R *ᵥ x) ⬝ᵥ (Hᵀ * H) *ᵥ R *ᵥ x + (x ⬝ᵥ x - (R *ᵥ x) ⬝ᵥ (R *ᵥ x))*b^2 := by
  let y := R *ᵥ x
  let w := H *ᵥ y - b • y
  have hc := hr.transposed zero_le_one w
  rw [one_mul] at hc
  have hx : x ⬝ᵥ Rᵀ *ᵥ w = y ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose,
    transpose_transpose, dotProduct_mulVec (R *ᵥ x) Hᵀ, ← mulVec_transpose,
    transpose_transpose, pull_vec]
  change (b • x + Rᵀ *ᵥ w) ⬝ᵥ (b • x + Rᵀ *ᵥ w) ≤
    (H *ᵥ y) ⬝ᵥ (H *ᵥ y) + (x ⬝ᵥ x - y ⬝ᵥ y)*b^2
  have he : H *ᵥ y = b • y + w := (add_sub_cancel _ _).symm
  rw [he, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
    dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (Rᵀ *ᵥ w) x, hx, dotProduct_comm w y]
  linarith only [hc]

theorem pull_right {R : Matrix J I ℝ} (hr : Halo.bounded R 1)
    (H : Matrix J J ℝ) (b : ℝ) (x : I → ℝ) :
    x ⬝ᵥ (pull R H b * (pull R H b)ᵀ) *ᵥ x ≤
    (R *ᵥ x) ⬝ᵥ (H * Hᵀ) *ᵥ R *ᵥ x + (x ⬝ᵥ x - (R *ᵥ x) ⬝ᵥ (R *ᵥ x))*b^2 := by
  have h := pull_square hr Hᵀ b x
  simpa only [pull_transpose, transpose_transpose] using h

end LogRank.Photon
