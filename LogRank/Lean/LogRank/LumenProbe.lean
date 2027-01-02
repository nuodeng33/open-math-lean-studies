module

public import LogRank.LumenBase

/-! One contraction controls both the retained sample and the section error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H I Z L : Type} [Fintype H] [Fintype I] [Fintype Z] [Fintype L]
  {D : Matrix Z H ℝ} {G : Matrix H H ℝ} {l : ℝ}

/-- Stack the regularized part with the rescaled residual. -/
def cascade (l : ℝ) (D : Matrix Z H ℝ) (G : Matrix H H ℝ) : Matrix (H ⊕ Z) H ℝ :=
  Matrix.fromRows G (l⁻¹ • (D * (1-G)))

theorem cascade_test (hl : 0 < l) (D : Matrix Z H ℝ) (G : Matrix H H ℝ)
    (v : H → ℝ) :
    l^2 * test (cascade l D G) v =
      en (D *ᵥ (v - G *ᵥ v)) + l^2 * en (G *ᵥ v) := by
  have h : test (cascade l D G) v =
      en (G *ᵥ v) + en ((l⁻¹ • (D * (1-G))) *ᵥ v) := by
    change en _ = _
    rw [en_sum,Fintype.sum_sum_type,en_sum,en_sum]
    rfl
  have hs (x : Z → ℝ) : en (l⁻¹ • x) = (l⁻¹)^2 * en x := by
    rw [en,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq]
    rfl
  rw [h,smul_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,hs,inv_pow,
    mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity : l^2 ≠ 0),one_mul,add_comm]

theorem cascade_short (hl : 0 < l) (hG : Shrink Dᵀ (l^2) G) :
    Contractive (cascade l D G) := by
  intro v
  have hm := hG.minimal v v
  rw [sub_self,mulVec_zero,show en (0 : Z → ℝ) = 0 from zero_dotProduct _,
    zero_add,transpose_transpose] at hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  rw [cascade_test hl]
  exact hm

theorem cascade_probe (hl : 0 < l) {Q : Matrix Z (H × L) ℝ} {w : L → ℝ}
    (hG : Shrink (sectionAt Q w)ᵀ (l^2) G) (M : Matrix H I ℝ) :
    l^2 * test (stack (cascade l (sectionAt Q w) G) I) (flat M) ≤ probe Q M w := by
  rw [← test_probe,stack_test,stack_test,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hm := hG.minimal (fun j => flat M (j,i)) 0
  rw [sub_zero,show en (0 : H → ℝ) = 0 from zero_dotProduct _,mul_zero,add_zero,
    transpose_transpose] at hm
  rw [cascade_test hl]
  exact hm

end LogRank.Lumen
