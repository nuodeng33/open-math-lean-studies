/-! Linear terms of the six-dimensional normalized trace. -/
namespace BranchPrym

variable {R : Type} [Lean.Grind.CommRing R]

theorem sixth (e s t : R) (h : e*e=0) :
    (s+t*e)^6 = s^6+(6*s^5*t)*e := by
  grind

theorem inverse (e u : R) (h : e*e=0) : (1+u*e)*(1-u*e) = 1 := by
  grind

def coefficient (s t u : R) := s^5*(6*t-s*u)

theorem first_term (e s t u : R) (h : e*e=0) :
    (s+t*e)^6*(1-u*e) = s^6+coefficient s t u*e := by
  rw [sixth e s t h]
  unfold coefficient
  grind

theorem shift (s t u b : R) : coefficient s (t+s*b) (u+6*b) =
    coefficient s t u := by
  unfold coefficient
  grind

theorem marker (e s t u q I D : R)
    (h : e*e=0) (hd : D=q^3*(1+u*e))
    (hi : D * I = (s+t*e)^6) :
    q^3*I = s^6+coefficient s t u*e := by
  have h1 := inverse e u h
  calc
    q^3*I = q^3*I*((1+u*e)*(1-u*e)) := by rw [h1]; grind
    _ = D*I*(1-u*e) := by rw [hd]; grind
    _ = _ := by rw [hi, first_term e s t u h]

end BranchPrym
