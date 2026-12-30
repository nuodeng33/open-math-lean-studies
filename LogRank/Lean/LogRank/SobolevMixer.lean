module

public import LogRank.SobolevKernel

/-! The two input copies of the weight cancel against the
output weight. This leaves a uniformly bounded operator at every filter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


def blend (H : Op Z d) :=
  shared H * kronecker (up Z d) (up Z d)

private theorem commute :
    prune Z d * kronecker (up Z d) (up Z d) =
      kronecker (up Z d) (up Z d) * prune Z d := by
  rw [up,kron_diag,prune,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext a
  exact mul_comm _ _

theorem blend_bound (hc : Moment.Contractive H) :
    Cost (blend (down Z d * H)) 8 := by
  have he : blend (down Z d * H) = Hᵀ * join Z d * prune Z d := by
    rw [blend,shared,Matrix.mul_assoc _ (prune Z d),commute,transpose_mul,down_symm,join]
    simp only [Matrix.mul_assoc]
  rw [he]
  have hu := ((cost_one hc.trans).comp join_cost zero_le_one).comp
    (prune_cost Z d) (by norm_num)
  rwa [one_mul,mul_one] at hu

theorem blend_pair (H : Op Z d) (x y : Coef Z d) :
    blend H *ᵥ Moment.tens x y = shared H *ᵥ Moment.tens
      (up Z d *ᵥ x) (up Z d *ᵥ y) := by
  rw [blend,← mulVec_mulVec,kron_tens]

theorem blend_swap (hv : central v) (j : ℕ) (x y : Coef Z d) :
    blend (probeAt v j) *ᵥ Moment.tens x y = blend (probeAt v j) *ᵥ Moment.tens y x := by
  rw [blend_pair,blend_pair,(genuine v j).exchange hv]

def attached (y z : Coef Z d) := down Z d *ᵥ concat (clean (up Z d *ᵥ y)) (up Z d *ᵥ z)

theorem attached_bound (y z : Coef Z d) :
    en (attached y z) ≤ 8 * (en y * en z) := by
  rw [attached,up_clean]
  apply (product _ _).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (clean_bound y)
    (en_nn z)) (by norm_num)

theorem apply_kernel {C : Op Z d} (hc : kernel v * C = H) (x y z : Coef Z d) :
    z ⬝ᵥ (blend (down Z d * H) *ᵥ Moment.tens x y) =
      x ⬝ᵥ (kernel v *ᵥ attached y (C *ᵥ z)) := by
  rw [blend_pair,shared_pair,adjoint,transpose_transpose,← physical hc,
    ← mulVec_mulVec,← mulVec_mulVec,hankel_product,
    kernel,attached,← mulVec_mulVec, mulVec_mulVec _ (up Z d) (down Z d),left,one_mulVec,
    ← mulVec_mulVec,adjoint (up Z d),up_symm]

end LogRank.Square.Fast.Sobolev
