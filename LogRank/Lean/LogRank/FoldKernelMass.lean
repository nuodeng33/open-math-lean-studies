module

public import LogRank.SquareSlotMass
public import LogRank.SobolevKernel

/-! Hilbert-Schmidt estimates for differences of word kernels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Square Square.Fast
open scoped Classical

variable {Z : Type} [Fintype Z] {d : ℕ}

theorem hankel_sub (v w : Key Z d → ℝ) : hankel (v-w) = hankel v - hankel w := by
  ext a b
  rw [Matrix.sub_apply]
  by_cases h : a = empty Z d <;> simp [hankel,mulVec_sub,h]

theorem hankel_diff_mass (v w : Key Z d → ℝ) :
    Angle.mass (hankel v - hankel w) ≤ ((d:ℝ)+1)*en (v-w) := by
  rw [← hankel_sub]
  exact hankel_mass _

theorem hankel_diff_cost (v w : Key Z d → ℝ) :
    Cost (hankel v - hankel w) (((d:ℝ)+1)*en (v-w)) :=
  (mass_cost _).weaken (hankel_diff_mass v w)

theorem kernel_mass (v : Key Z d → ℝ) :
    Angle.mass (Sobolev.kernel v) ≤ ((16:ℝ)^d)^2 * (((d:ℝ)+1)*en v) := by
  unfold Sobolev.kernel
  apply (Sobolev.up_cost.right_mul (by positivity) _).trans
  apply (mul_le_mul_of_nonneg_left (Sobolev.up_cost.frobenius _) (by positivity)).trans
  rw [← mul_assoc,← mul_pow,← mul_pow,show (4:ℝ)*4 = 16 from by norm_num]
  exact mul_le_mul_of_nonneg_left (hankel_mass v) (by positivity)

theorem kernel_sub (v w : Key Z d → ℝ) :
    Sobolev.kernel (v-w) = Sobolev.kernel v - Sobolev.kernel w := by
  rw [Sobolev.kernel,hankel_sub,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem kernel_diff_mass (v w : Key Z d → ℝ) :
    Angle.mass (Sobolev.kernel v - Sobolev.kernel w) ≤
      ((16:ℝ)^d)^2 * (((d:ℝ)+1)*en (v-w)) := by
  rw [← kernel_sub]
  exact kernel_mass _

theorem kernel_diff_cost (v w : Key Z d → ℝ) :
    Cost (Sobolev.kernel v - Sobolev.kernel w) (((16:ℝ)^d)^2 * (((d:ℝ)+1)*en (v-w))) :=
  (mass_cost _).weaken (kernel_diff_mass v w)

end LogRank.Fold
