module

public import LogRank.AimTail

/-! Diagonal contraction of two auxiliary indices and its exact adjoint. -/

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

def diagonalSum (Q : Matrix Z (H × L) ℝ) (M : Type) :
    Matrix Z ((H × M) × (L × M)) ℝ :=
  Matrix.of fun z x => if x.1.2 = x.2.2 then Q z (x.1.1,x.2.1) else 0

def joined (Q : Matrix Z (H × L) ℝ) (M : Type) [Fintype M] :=
  (√(Fintype.card M:ℝ))⁻¹ • diagonalSum Q M

omit [Fintype H] [Fintype L] in
theorem diagonal_adj (he : flat A = Qᵀ *ᵥ z) (M : Type) :
    flat (stack A M) = (diagonalSum Q M)ᵀ *ᵥ z := by
  funext ⟨⟨i,k⟩,j,l⟩
  by_cases h : k = l
  · simpa only [flat,stack,diagonalSum,transpose_apply,of_apply,ite_eq_left h,mulVec,dotProduct] using
      congrFun he (i,j)
  simp [flat,stack,diagonalSum,mulVec,dotProduct,h]

theorem stack_mass (A : Matrix H L ℝ) (M : Type) [Fintype M] :
    Angle.mass (stack A M) = (Fintype.card M:ℝ) * Angle.mass A := by
  simp [Angle.mass_sum,Fintype.sum_prod_type,stack,ite_pow,Finset.mul_sum]

theorem joined_short (hQ : Contractive Q) (hm : 0 < Fintype.card M) :
    Contractive (joined Q M) := by
  suffices h : Contractive (joined Q M)ᵀ by simpa only [transpose_transpose] using h.trans
  intro z
  let A : Matrix H L ℝ := Matrix.of fun i j => (Qᵀ *ᵥ z) (i,j)
  have he : flat A = Qᵀ *ᵥ z := rfl
  rw [joined,transpose_smul,test_scale,test,← diagonal_adj he,flat_mass,stack_mass,
    inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity)]
  rw [← flat_mass,he]
  exact hQ.trans z

end LogRank.Pulse
