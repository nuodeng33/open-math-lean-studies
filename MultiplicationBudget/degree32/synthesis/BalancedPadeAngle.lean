import Mathlib.Tactic

namespace MF25.BalancedPadeAngle

variable {K : Type*} [Field K]

/-- Read the signed half-difference coordinate from the two high angular rows. -/
theorem angular_readout {F E D H J a y : K}
    (hF : F ≠ 0) (hJ : J ≠ 0)
    (hp : F*a^2+E=0) (hq : y*D*a^2+J*a+y*H=0) :
    a = y*(E*D-F*H)/(F*J) := by
  apply (eq_div_iff (mul_ne_zero hF hJ)).2
  linear_combination F*hq-y*D*hp

/-- The sextic and a choice y²=w recover the two angular rows on the two guard units. -/
theorem angular_inverse {F E D H J T y : K}
    (hF : F ≠ 0) (hJ : J ≠ 0) (hw : F=y^2*T)
    (h : (F*H-E*D)^2+T*E*J^2=0) :
    let a := y*(E*D-F*H)/(F*J)
    F*a^2+E=0 ∧ y*D*a^2+J*a+y*H=0 := by
  let a := y*(E*D-F*H)/(F*J)
  change F*a^2+E=0 ∧ y*D*a^2+J*a+y*H=0
  have hA : F*J*a=y*(E*D-F*H) := by
    dsimp [a]
    field_simp
  have hZ : (F*J^2)*(F*a^2+E)=0 := by
    calc
      _ = (F*J*a)^2+E*F*J^2 := by ring
      _ = (y*(E*D-F*H))^2+E*F*J^2 := by rw [hA]
      _ = y^2*((F*H-E*D)^2+T*E*J^2) := by rw [hw]; ring
      _ = 0 := by rw [h]; ring
  have hp := (mul_eq_zero.mp hZ).resolve_left (mul_ne_zero hF (pow_ne_zero 2 hJ))
  refine ⟨hp, ?_⟩
  have hq : F*(y*D*a^2+J*a+y*H)=0 := by
    linear_combination y*D*hp+hA
  exact (mul_eq_zero.mp hq).resolve_left hF

/-- Clearing the Cramer minors is valid even at a singular four-row matrix. -/
theorem signed_high_constraints {S δ r t v u a D H : K}
    (hc : S*((r-2)*(t-2)+1)=0)
    (hr : D*a^2-2*a*(v*(a*r)+u*(a*t))+H=0) :
    let N := δ*S
    let R := r*N
    let V := t*N
    let P := δ*a^2
    (R-2*N)*(V-2*N)+N^2=0 ∧ P*(D*N-2*v*R-2*u*V)+H*N*δ=0 := by
  dsimp
  constructor
  · linear_combination (δ^2*S)*hc
  · linear_combination (δ^2*S)*hr

#print axioms angular_readout
#print axioms angular_inverse
#print axioms signed_high_constraints
end MF25.BalancedPadeAngle
