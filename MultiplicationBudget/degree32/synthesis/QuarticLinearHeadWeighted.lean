import Mathlib.Tactic
namespace MF25.QuarticLinearHeadWeighted
variable {K : Type*} [Field K] [CharZero K]

theorem empty_cone (p r b : K) (hb : b ≠ 0)
    (h6 : (r+p^2)^2=0) (h3 : 5*b*p^2*(p^2-3*r)=0) :
    p=0 ∧ r=0 := by
  have hr : r= -p^2 := by linear_combination pow_eq_zero h6
  rw [hr] at h3
  have h : (20*b)*p^4=0 := by linear_combination h3
  have hp := pow_eq_zero ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hb))
  exact ⟨hp,by simp [hr,hp]⟩

#print axioms empty_cone
end MF25.QuarticLinearHeadWeighted
