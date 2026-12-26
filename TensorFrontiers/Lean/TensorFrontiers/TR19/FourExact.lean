module

public import TensorFrontiers.TR19.FourMixed.Twins
public import TensorFrontiers.TR19.FourMixed.Quad
public import TensorFrontiers.TR19.FourNine
public import TensorFrontiers.TR19.FourPfaffian

/-! Six four-mode formats where simply multiplying the sharp three-mode
mass by the first dimension gives a strict upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

namespace FourMixed

theorem quad : tau ![5,5,6,7] = 1 / Real.sqrt 134 := by
  apply quad_exact
  intro T
  exact FourNine.nine_zero (Hopf.Many.zero_property 9) (output T) (out_cont T)
    (fun x y z => by simpa using out_x T x y z (-1))
    (fun x y z => by simpa using out_y T x y z (-1))
    (fun x y z => by simpa using out_z T x y z (-1))

end FourMixed

namespace FourPfaffian

theorem square : tau ![3,3,6,6] = 1 / Real.sqrt 46 :=
  six (Hopf.Many.zero_property 4)

/-- An independent proof of the same value as `FourMixed.paired_six`. -/
theorem rectangle : tau ![3,3,6,7] = 1 / Real.sqrt 50 :=
  seven (Hopf.Many.zero_property 4)

end FourPfaffian

end TensorFrontiers.TR19
