import FixedCurveConic

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

def eta (D : Diagonal A S) := D.d - D.l - D.r

def traceEta (D : Diagonal A S) := D.t - D.u - D.v

theorem eta_pair (D : Diagonal A S) (x : A) :
    traceEta D (eta D x) = (-2 : ℚ) • x := by
  simp only [traceEta,eta,LinearMap.sub_apply,map_sub,D.td,D.tl,D.tr,D.ud,D.ul,D.ur,
    D.vd,D.vl,D.vr]
  module

theorem no_axes (D : Diagonal A S) (x : A) :
    D.u (eta D x) = 0 ∧ D.v (eta D x) = 0 := by
  simp [eta,D.ud,D.ul,D.ur,D.vd,D.vl,D.vr]

end FixedCurve
