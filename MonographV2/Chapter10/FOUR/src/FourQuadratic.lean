import FourBinomial
namespace MF01.FourBoundary
open Polynomial
theorem chart_discriminant (s t e F G : ℝ) :
    let α := -2*s*t
    let v := -2*e*F
    let w := -2*e*G
    let z := α*e^2-2*F*G
    z^2+2*α*v*w = (α*e^2+2*F*G)^2 := by
  dsimp
  ring

theorem chart_quadratic (s t e F G : ℝ) :
    let α := -2*s*t
    let v := -2*e*F
    let w := -2*e*G
    let z := α*e^2-2*F*G
    α*(e^2)^2-z*e^2-v*w/2 = 0 := by
  dsimp
  ring

theorem chart_lift_positive_root (α v w z y : ℝ) (hy : 0 < y)
    (hq : α*y^2-z*y-v*w/2=0) :
    ∃ s t e F G : ℝ, 0 < e ∧ α = -2*s*t ∧ v = -2*e*F ∧
      w = -2*e*G ∧ z = α*e^2-2*F*G := by
  let e := Real.sqrt y
  have he : 0 < e := Real.sqrt_pos.2 hy
  have hes : e^2 = y := Real.sq_sqrt hy.le
  refine ⟨1,-α/2,e,-v/(2*e),-w/(2*e),he,by ring,?_,?_,?_⟩
  · field_simp
  · field_simp
  · field_simp
    rw [show e^4 = y^2 by rw [← hes]; ring, hes]
    nlinarith [hq]
#print axioms chart_discriminant
#print axioms chart_quadratic
#print axioms chart_lift_positive_root
end MF01.FourBoundary
