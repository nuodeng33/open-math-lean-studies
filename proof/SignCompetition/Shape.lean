module

public import SignCompetition.Circuit

/-! Coordinates of a centered monic degree-sixteen output.
The entries h[3] and r[3] are unused. Their cubic coefficients are
encoded by α and z. All variables here are real. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace SignCompetition.Four

abbrev Top := Fin 7 → ℝ
abbrev Low := Fin 5 → ℝ

def high (h : Top) (α x : ℝ) : ℝ :=
  x^8 + h 6*x^6 + h 5*x^5 + h 4*x^4 + (α+h 6*h 5/2)*x^3 +
    h 2*x^2 + h 1*x + h 0

def low (h : Top) (r : Low) (v w z x : ℝ) : ℝ :=
  v*x^6 + w*x^5 + r 4*x^4 + (z+(h 6*w+h 5*v)/2)*x^3 +
    r 2*x^2 + r 1*x + r 0

def shape (h : Top) (r : Low) (α v w z x : ℝ) : ℝ :=
  (high h α x)^2 + low h r v w z x

def model (h : Top) (r : Low) (α e F G x : ℝ) : ℝ :=
  shape h r α (-2*e*F) (-2*e*G) (α*e^2-2*F*G) x

end SignCompetition.Four
