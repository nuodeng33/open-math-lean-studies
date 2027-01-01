import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Trig
variable {K : Type*} [Field K]

def legendre (v l r : K) := v^2=l*(l-1)*(l-r)

structure Points (K : Type*) [Field K] where
  a : K
  b : K
  R : K
  x : K
  w : K
  Y : K
  units : a*b=1
  branch : (a-b)^2= -4*x
  avoid : 1-R ≠ 0
  chart : w-R*b ≠ 0
  curve : Y^2=(w-a)*(w-b)*(w-R*a)*(w-R*b)

namespace Points
variable (P : Points K)

noncomputable def h := (P.a-P.R*P.b)/(P.a-P.R*P.a)
noncomputable def l := P.h * ((P.w-P.R*P.a)/(P.w-P.R*P.b))
noncomputable def v := P.h*(P.R*P.a-P.R*P.b)*P.Y/((1-P.R)*(P.w-P.R*P.b)^2)
noncomputable def lam := 1+4*P.x*P.R/(1-P.R)^2

theorem denominator : (P.a-P.R*P.a)*(P.b-P.R*P.b)=(1-P.R)^2 := by
  linear_combination (1-P.R)^2*P.units

theorem nonzero : P.a-P.R*P.a ≠ 0 ∧ P.b-P.R*P.b ≠ 0 := by
  have h : (P.a-P.R*P.a)*(P.b-P.R*P.b) ≠ 0 := by
    rw [P.denominator]
    exact pow_ne_zero 2 P.avoid
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

theorem cross :
    P.lam = P.h*((P.b-P.R*P.a)/(P.b-P.R*P.b)) := by
  unfold lam h
  rw [div_mul_div_comm,P.denominator]
  have ha := P.avoid
  field_simp
  linear_combination -(1-P.R)^2*P.units + P.R*P.branch

theorem chart_left (a c d w : K) (ha : a-c ≠ 0) (hw : w-d ≠ 0) :
    (a-d)/(a-c)*((w-c)/(w-d))-1=(c-d)*(w-a)/((a-c)*(w-d)) := by
  field_simp
  ring

theorem chart_right (b c d w : K) (hb : b-d ≠ 0) (hw : w-d ≠ 0) :
    (w-c)/(w-d)-(b-c)/(b-d)=(c-d)*(w-b)/((b-d)*(w-d)) := by
  field_simp
  ring

theorem left :
    P.l-1 = (P.R*P.a-P.R*P.b)*(P.w-P.a)/
                   ((P.a-P.R*P.a)*(P.w-P.R*P.b)) := by
  exact chart_left _ _ _ _ P.nonzero.1 P.chart

theorem right :
    P.l-P.lam = P.h*((P.R*P.a-P.R*P.b)*(P.w-P.b)/
                   ((P.b-P.R*P.b)*(P.w-P.R*P.b))) := by
  rw [P.cross]
  unfold l
  rw [← mul_sub, chart_right _ _ _ _ P.nonzero.2 P.chart]

theorem maps : legendre P.v P.l P.lam := by
  unfold legendre
  rw [P.left,P.right]
  unfold v l
  rw [div_pow,mul_pow (1-P.R),← P.denominator,mul_pow _ P.Y,P.curve]
  have ha := P.nonzero.1
  have hb := P.nonzero.2
  have hw := P.chart
  field_simp

end Points
end Trig
