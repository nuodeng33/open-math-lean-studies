import Mathlib.Tactic

namespace MF25.OuterPacket
variable {K : Type*} [Field K] [CharZero K]

/-- Newton's three moment relations and the true deficit-five row, after
taking a common fraction of the outer roots. -/
theorem moment_obstruction (w h : K)
    (h₅ : 6*(w*h+w^2-w)=2*h-1-3*(1-2*w)^2) :
    (3*w-1)*(h+3*w-2)=0 := by linear_combination (1/2:K)*h₅

/-- No allocation of eight or twelve roots of the outer 28-gon has w=1/3. -/
theorem pure_28_excluded (h w : K) (hw : w=8/28 ∨ w=12/28)
    (hc : (3*w-1)*(h+3*w-2)=0)
    (h₈ : h ≠ 2-3*(8/28:K)) (h₁₂ : h ≠ 2-3*(12/28:K)) : False := by
  rcases hw with rfl | rfl
  · apply h₈
    have hn : 3*(8/28:K)-1 ≠ 0 := by norm_num
    linear_combination (mul_eq_zero.mp hc).resolve_left hn
  · apply h₁₂
    have hn : 3*(12/28:K)-1 ≠ 0 := by norm_num
    linear_combination (mul_eq_zero.mp hc).resolve_left hn

omit [CharZero K] in
/-- In the two-ring model these four exact identities leave an affine
equation in the transcendental coefficient. -/

theorem mixed_moment (a b c d h x u v : K)
    (hx : 6*x=2*h+15*a*b-3*a-3*b-1)
    (hf : 6*(c*(h-1)+(d-c)*(x-a*b)+u*v)=2*h-1-3*a*b) :
    2*(1-2*c-d)*h =
      1+3*a*b-6*c+(d-c)*(9*a*b-3*a-3*b-1)+6*u*v := by
  linear_combination (d-c)*hx-hf

theorem three_quartets (t l a : K) (hl : 7*l+t=3)
    (pivot : 1+2*t ≠ 0) (ha : (1+2*t)*a=1-2*l) :
    a=1/7 := by
  apply (mul_left_cancel₀ pivot)
  rw [ha]
  linear_combination (-2/7:K)*hl

theorem three_quartets_head (h t l : K) (hl : 7*l+t=3)
    (pivot : 1+2*t ≠ 0)
    (hc : 6*(l*h+t*((2*h+15*(1/7)^2-6*(1/7)-1)/6)
       -(3/49+6*l/7)+(3/7)^2)=2*h-1-3*(1/7)^2) :
    h=5/7 := by
  have H : (1+2*t)*(h-5/7)=0 := by
    linear_combination (7/4:K)*hc+((-3/2:K)*h+9/7)*hl
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left pivot)

end MF25.OuterPacket
#print axioms MF25.OuterPacket.moment_obstruction
#print axioms MF25.OuterPacket.pure_28_excluded
#print axioms MF25.OuterPacket.mixed_moment

#print axioms MF25.OuterPacket.three_quartets
#print axioms MF25.OuterPacket.three_quartets_head
