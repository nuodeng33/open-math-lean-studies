import Mathlib.Tactic
namespace MF25.QuarticLinearHeadLast
variable {K : Type*} [Field K]

theorem quadratic_obstruction (p r b n : K) (hb : b ≠ 0) (hn : n ≠ 0)
    (hi : 3*b*(r+p^2)^2=n) (ho : 5*b*p^2*(p^2-3*r)+n=0) :
    p ≠ 0 ∧ (6*(r/p^2)-9)^2= -15 := by
  have hc : b*(3*r^2-9*p^2*r+8*p^4)=0 := by linear_combination hi+ho
  have h := (mul_eq_zero.mp hc).resolve_left hb
  have hp : p ≠ 0 := by
    intro hh
    rw [hh] at ho
    apply hn
    simpa using ho
  refine ⟨hp, ?_⟩
  field_simp
  linear_combination 12*h

#print axioms quadratic_obstruction
end MF25.QuarticLinearHeadLast
