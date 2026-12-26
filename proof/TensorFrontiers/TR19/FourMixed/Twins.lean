module

public import TensorFrontiers.TR19.FourMixed.Double
public import TensorFrontiers.TR19.Hopf.FiveZero

/-! The parity calculation for five spheres forces a slice with two orthogonal
kernel directions. The remaining two slices satisfy the sharp three-mode bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.FourMixed

theorem paired {c : ℕ} (hc : c = 5 ∨ c = 6) :
    tau ![3,3,c,c+1] = 1 / Real.sqrt (3 * (3 * (c : ℝ) - 1) - 1) := by
  apply paired_exact hc
  intro T
  exact Hopf.five_zero hc (output T) (out_cont T)
    (fun x y z => by simpa using out_x T x y z (-1))
    (fun x y z => by simpa using out_y T x y z (-1))
    (fun x y z => by simpa using out_z T x y z (-1))

theorem paired_five : tau ![3,3,5,6] = 1 / Real.sqrt 41 := by
  have h := paired (c := 5) (.inl rfl)
  norm_num at h ⊢
  exact h

theorem paired_six : tau ![3,3,6,7] = 1 / Real.sqrt 50 := by
  have h := paired (c := 6) (.inr rfl)
  norm_num at h ⊢
  exact h

end TensorFrontiers.TR19.FourMixed
