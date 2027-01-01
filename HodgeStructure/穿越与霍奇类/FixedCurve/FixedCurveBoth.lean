import FixedCurveBlow

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} (T : Transfer F.flip B Q)

def send := (toBase T).comp ((line G).comp (eta D))

def read := (traceEta D).comp ((unline G).comp (fromBase T))

theorem two_coeff (x : A) : read T (send T x) = (8 : ℚ) • x := by
  simp only [send,read,LinearMap.comp_apply,retraces T (fixes_pair F x),line_pair,
    map_smul,eta_pair]
  module

end FixedCurve
