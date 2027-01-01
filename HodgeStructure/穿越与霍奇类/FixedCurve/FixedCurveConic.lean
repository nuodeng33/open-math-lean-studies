import FixedCurveBase

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

def line (G : Lines S V) := G.a - G.b

def unline (G : Lines S V) := G.t - G.u

theorem line_pair (G : Lines S V) (x : S) :
    unline G (line G x) = (-4 : ℚ) • x := by
  simp only [unline,line,LinearMap.sub_apply,map_sub,G.ta,G.tb,G.ua,G.ub]
  module

end FixedCurve
