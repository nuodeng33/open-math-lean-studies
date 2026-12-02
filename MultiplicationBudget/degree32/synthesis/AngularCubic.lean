import Mathlib.Tactic

/-! Residue-field obstruction at the critical cubic scale of the B pencil. -/
namespace MF25.AngularCubic
variable {F : Type*} [Field F] [CharZero F]

private def P (u : F) := 16*u^3+12*u^2+8*u-1
private def D (u : F) := 12*u^2+36*u-13
private def H (u : F) := 160*u-48
private def X (u : F) := 60*u^2+20*u-17
private def Y (u : F) := -12*u^2+4*u+1
private def V (u : F) := 5-12*u^2-36*u
private def N (u : F) :=
  (16*(8*u^3+18*u-2)+8*V u)*D u*H u +
  (16*(12*u^2-52*u+7)-16*V u)*(X u*D u+Y u*H u) +
  16*(32*u-32)*X u*Y u

private theorem coprime_heads {u : F} (hp : P u=0) (hn : N u=0) : False := by
  have h : (-24972733440*u^5-8571013632*u^4+15466753536*u^3-
      325107456*u^2-5388083392*u+2936792160)*P u+
      (765096*u^2+674394*u+476635)*N u = 6229852160 := by
    unfold P N D H X Y V
    ring
  rw [hp,hn] at h
  norm_num at h

/-- Row seven is used only when the normalized tenth and ninth rows both
vanish. The tenth output itself is allowed to have a pole. -/
theorem absurd_integral (u v x y : F)
    (h11 : 4*x*y+4*x+4*y-1=0)
    (h9 : 10*u+4*v-1+(4*v+2)*y=0)
    (h7 : x=y → -4*x*y+x+y=0)
    (h6 : 4*u^3-7*u-4*v+1+(12*u^2+36*u+16*v-5)*x=0)
    (h5 : 4*u^3-7*u-4*v+1+(12*u^2+36*u+16*v-5)*y=0)
    (h3 : 8*u^3+12*u^2*(x+y)+32*u*x*y-52*u*(x+y)+18*u
      -16*v*(x+y)+8*v-32*x*y+7*(x+y)-2=0) : False := by
  by_cases eq : x=y
  · subst y
    have hs := h7 rfl
    have hx : 10*x=1 := by linear_combination h11+hs
    have hc : (4:F)=0 := by linear_combination (10*x-4)*hx+25*hs
    norm_num at hc
  · have hc : (12*u^2+36*u+16*v-5)*(x-y)=0 := by linear_combination h6-h5
    have hg := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr eq)
    have hp : P u=0 := by unfold P; linear_combination 4*h5+(1-4*y)*hg
    have hv : V u=16*v := by unfold V; linear_combination -hg
    have hy : D u*y=Y u := by unfold D Y; linear_combination -4*h9+(y+1)*hg
    have hx : H u*x=X u := by
      unfold H X
      unfold D Y at hy
      linear_combination (12*u^2+36*u-13)*h11-(4*x+4)*hy
    apply coprime_heads hp
    unfold N
    rw [hv,← hx,← hy]
    linear_combination 16*D u*H u*h3

#print axioms absurd_integral
end MF25.AngularCubic
