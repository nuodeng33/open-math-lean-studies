module

public import LogRank.SwapDualBuild

/-! A rectangular contraction bounds every signed trace test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J]

def flatten (D : J → Matrix I I ℝ) : Matrix I (I × J) ℝ :=
  Matrix.of fun i p => D p.2 i p.1

theorem Budget_mul {D : J → Matrix I I ℝ} (h : Budget D l)
    [Fintype Z] (B : Matrix Z I ℝ) : mass (B*flatten D) ≤ l * mass B := by
  have he (j : J) (i : Z) (c : I) :
      (B * flatten D) i (c,j) = ((D j)ᵀ *ᵥ B i) c := by
    rw [mulVec_transpose]
    rfl
  rw [mass_sum,mass_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type,sum_comm]
  simpa only [he,sq,dotProduct] using h (B i)

theorem Budget_pair {D : J → Matrix I I ℝ} (hs : 0 ≤ s) (hd : Budget D (s^2))
    (M : Matrix I (I × J) ℝ) :
    (M*(flatten D)ᵀ).trace ≤ s * nuclear M := by
  obtain ⟨_,_,B,C,h,hb,hc⟩ := nuclear_factors M
  have hv := trace_cauchy C (Bᵀ*flatten D)
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← h] at hv
  have hm : mass (Bᵀ*flatten D) ≤ s^2 * nuclear M :=
    (Budget_mul hd Bᵀ).trans_eq (by rw [mass_trans B,hb])
  apply le_of_sq_le_sq _ (mul_nonneg hs (nuclear_nn M))
  exact hv.trans ((mul_le_mul hc hm (mass_nn _) (nuclear_nn _)).trans_eq (by ring))

theorem outer_pair (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    (vecMulVec u v * Aᵀ).trace = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [mulVec_transpose,← dotProduct_mulVec]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,vecMulVec_apply,mulVec,
    dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.SwapDual
