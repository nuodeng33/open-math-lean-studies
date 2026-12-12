import Mathlib.Tactic

namespace MF25.ARealFiniteFlag

theorem negative_flag (x : ℝ) (hx : 0 ≤ x) :
    let m := (1+x/4)/2
    let g := 1+x/2
    let c := (4+3*x/2)/(3+3*x/4)
    let F := -2*g^2 - 4*g - 2*c + 4*m + x*(-2 + 9*c/2 - 4*m)
    F = -(6*x^3 + 15*x^2 + 84*x + 160)/(6*(x+4)) ∧ F < 0 := by
  intro m g c F
  have he : F = -(6*x^3 + 15*x^2 + 84*x + 160)/(6*(x+4)) := by
    unfold F c g m
    field_simp
    ring
  refine ⟨he, ?_⟩
  rw [he, neg_div]
  exact neg_neg_of_pos (by positivity)

theorem elimination {K : Type*} [Field K] [CharZero K] (p q r d A J : K)
    (hpq : p*q ≠ 0) (h₁ : 5*p*q*r/2 - 3*p*q*d/4 = 0)
    (h₂ : 2*p*q*r + p*q*d/2 + A = 0) :
    r = 3*d/10 ∧ 11*p*q*d = -10*A ∧ -p^2*q*r + p^2*q*d + J = J - 7*p*A/11 := by
  have hr : r = 3*d/10 := by
    apply mul_left_cancel₀ hpq
    linear_combination 2 * h₁ / 5
  have hd : 11*p*q*d = -10*A := by linear_combination 10*h₂ - 8*h₁
  refine ⟨hr, hd, ?_⟩
  rw [hr]
  linear_combination 7*p*hd/110

#print axioms negative_flag
#print axioms elimination

end MF25.ARealFiniteFlag
