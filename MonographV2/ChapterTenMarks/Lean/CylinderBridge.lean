import Cylinder
import LongitudeGraph
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
noncomputable section
theorem forward_eq_longitude (r : ℝ) (z : C) (s : ℝ) :
    forward r (z,s) = longitudePoint r z s := by
  funext i
  fin_cases i <;> rfl
#print axioms forward_eq_longitude
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
