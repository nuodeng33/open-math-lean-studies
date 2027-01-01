import FixedCurveBoth

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} (T : Transfer F.flip B Q)

def recover := (8 : ℚ)⁻¹ • read T

theorem read_send (x : A) : recover T (send T x) = x := by
  rw [recover,LinearMap.smul_apply,two_coeff]
  module

theorem send_inj : Function.Injective (send T) :=
  (show Function.LeftInverse (recover T) (send T) from read_send T).injective

theorem linear_split : (recover T).comp (send T) = LinearMap.id := by
  ext x
  exact read_send T x

end FixedCurve
