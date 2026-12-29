module

public import LogRank.SlotMenuCore
public import LogRank.BlockTiltPairs

/-! Tensoring two lists row by row multiplies their true rank bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix Angle BlockTilt
open scoped Classical Kronecker
variable {X I J : Type}

def jointRows (P : Matrix X I ℝ) (Q : Matrix X J ℝ) : Matrix X (I × J) ℝ :=
  Matrix.of fun x => tensor (P x) (Q x)

variable [Fintype I] [Fintype J]

theorem jointRows_dot (P : Matrix X I ℝ) (Q : Matrix X J ℝ) (i j : X) :
    jointRows P Q i ⬝ᵥ jointRows P Q j = (P i ⬝ᵥ P j) * (Q i ⬝ᵥ Q j) :=
  mul_dot _ _ _ _

variable [Fintype X]

private theorem factor (P : Matrix X I ℝ) :
    ∃ (Z : Type) (_ : Fintype Z) (A : Matrix X Z ℝ) (B : Matrix Z I ℝ),
      Fintype.card Z = P.rank ∧ A*B = P := by
  let V := LinearMap.range P.mulVecLin
  obtain ⟨F⟩ := frameOfSpace V
  refine ⟨_,inferInstance,F.B,F.Bᵀ * P,?_,?_⟩
  · rw [Fintype.card_fin]
    exact Matrix.finrank_range_mulVecLin P
  rw [← Matrix.mul_assoc]
  apply mulVec_injective
  funext u
  rw [← mulVec_mulVec]
  exact F.fix ⟨u,rfl⟩

theorem jointRows_rank (P : Matrix X I ℝ) (Q : Matrix X J ℝ) :
    (jointRows P Q).rank ≤ P.rank * Q.rank := by
  obtain ⟨A,_,L,R,ha,he⟩ := factor P
  obtain ⟨B,_,U,V,hb,hf⟩ := factor Q
  have h : jointRows P Q = ((L ⊗ₖ U)*(R ⊗ₖ V)).submatrix (fun x => (x,x)) id := by
    rw [← Matrix.mul_kronecker_mul,he,hf]
    rfl
  rw [h]
  refine (rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans ?_)
  exact (L ⊗ₖ U).rank_le_card_width.trans_eq (by rw [Fintype.card_prod,ha,hb])

end LogRank.SlotMenu
