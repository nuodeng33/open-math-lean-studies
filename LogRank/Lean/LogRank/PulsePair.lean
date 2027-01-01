module

public import LogRank.PulseJoin

/-! The joined test on independent matrices equals the original test divided by the width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L M Z Y : Type} [Fintype H] [Fintype L] [Fintype M] [Fintype Z]
    {C : Matrix H H ℝ} {D : Matrix L L ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B : Matrix H L ℝ} {F : Matrix H M ℝ} {G : Matrix L M ℝ}
    {ρ a : ℝ} {z : Z → ℝ}

omit [Fintype Z] in
theorem diagonal_apply (Q : Matrix Z (H × L) ℝ) (F : Matrix H M ℝ) (G : Matrix L M ℝ) :
    diagonalSum Q M *ᵥ tens (flat F) (flat G) = Q *ᵥ flat (F * Gᵀ) := by
  funext z
  simp [mulVec,dotProduct,tens,flat,diagonalSum,Fintype.sum_prod_type,ite_mul,
    Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem kron_flat (C : Matrix H H ℝ) (D : Matrix L L ℝ) (A : Matrix H L ℝ) :
    kronecker C D *ᵥ flat A = flat (C * A * Dᵀ) := by
  funext ⟨i,j⟩
  rw [Matrix.mul_assoc]
  simp only [mulVec,dotProduct,flat,Matrix.mul_apply,transpose_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  change C i k * D j l * _ = _
  ring

def compressed (Q : Matrix Z (H × L) ℝ) (C : Matrix H H ℝ) (D : Matrix L L ℝ) :=
  Q * kronecker Cᵀ Dᵀ

theorem compressed_short (hQ : Contractive Q) (hC : Contractive C) (hD : Contractive D) :
    Contractive (compressed Q C D) :=
  dim_compose hQ (adv_contract_kron hC.trans hD.trans)

theorem compressed_adj (h : flat B = Qᵀ *ᵥ z) (C : Matrix H H ℝ) (D : Matrix L L ℝ) :
    flat (C * B * Dᵀ) = (compressed Q C D)ᵀ *ᵥ z := by
  rw [compressed,transpose_mul,← mulVec_mulVec,← h,← kron_flat]
  rfl

theorem joined_test (Q : Matrix Z (H × L) ℝ) (C : Matrix H H ℝ) (D : Matrix L L ℝ)
    (F : Matrix H M ℝ) (G : Matrix L M ℝ) :
    test (joined (compressed Q C D) M) (tens (flat F) (flat G)) =
      (Fintype.card M:ℝ)⁻¹ * test Q (flat (Cᵀ * F * (Dᵀ * G)ᵀ)) := by
  rw [joined,test_scale,inv_pow,Real.sq_sqrt (by positivity), test,diagonal_apply,
    compressed,← mulVec_mulVec,kron_flat,transpose_mul]
  simp only [Matrix.mul_assoc, test]

end LogRank.Pulse
