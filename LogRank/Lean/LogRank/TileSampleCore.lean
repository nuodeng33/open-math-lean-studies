module

public import LogRank.MailStableCore

/-! The projections of the ambient coordinate vectors represent evaluation
on the subspace. Their total squared length is its real dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Module
open scoped Classical

variable {X : Type} [Fintype X]

def sample (P : Submodule ℝ (EuclideanSpace ℝ X)) (i : X) : P :=
  P.orthogonalProjectionOnto (EuclideanSpace.single i (1:ℝ))

theorem sample_eval (P : Submodule ℝ (EuclideanSpace ℝ X)) (i : X) (v : P) :
    inner ℝ (sample P i) v = (v : EuclideanSpace ℝ X) i := by
  rw [sample,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    EuclideanSpace.inner_single_left,map_one,one_mul]

theorem sample_inner (P : Submodule ℝ (EuclideanSpace ℝ X)) (i : X)
    (v : EuclideanSpace ℝ X) (hv : v ∈ P) :
    inner ℝ (sample P i : EuclideanSpace ℝ X) v = v i :=
  sample_eval P i ⟨v,hv⟩

theorem sample_sq (P : Submodule ℝ (EuclideanSpace ℝ X)) :
    ∑ i, ‖sample P i‖^2 = (finrank ℝ P : ℝ) := by
  let e := stdOrthonormalBasis ℝ P
  have he (j : Fin (finrank ℝ P)) :
      ∑ i, (inner ℝ (sample P i) (e j))^2 = 1 := by
    simp only [sample_eval,← EuclideanSpace.real_norm_sq_eq,Submodule.norm_coe,e.norm_eq_one,one_pow]
  simp_rw [← e.sum_sq_inner_left]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end LogRank.Tile
