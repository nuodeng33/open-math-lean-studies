import TrigLegendre

namespace Trig
variable {K : Type*} [Field K]

structure Surface (K : Type*) [Field K] where
  R : K
  x : K
  w : K
  z : K
  U : K
  avoid : 1-R ≠ 0
  equation : (1-R*w)*(1-w)*(1-z^2)=x
  chart : (1-R)*U=2*R*w-1-R

namespace Surface
variable (S : Surface K)

def l := S.U^2
def v := S.U*(S.U^2-1)*S.z
noncomputable def lam := 1+4*S.x*S.R/(1-S.R)^2

theorem rad : (1-S.R)^2*(S.U^2-1)=4*S.R*((1-S.R*S.w)*(1-S.w)) := by
  linear_combination ((1-S.R)*S.U+2*S.R*S.w-1-S.R)*S.chart

theorem branch : S.U^2-S.lam=(S.U^2-1)*S.z^2 := by
  unfold lam
  have hs := S.avoid
  field_simp
  linear_combination (1-S.z^2)*S.rad + 4*S.R*S.equation

theorem maps : legendre S.v S.l S.lam := by
  unfold legendre v l
  rw [S.branch]
  ring

theorem tangent : 2*S.U*(2*S.R/(1-S.R))*((1-S.R*S.w)*(1-S.w)*S.z)
       = (1-S.R)*S.v := by
  unfold v
  have hs := S.avoid
  field_simp
  linear_combination -S.U*S.z*S.rad

end Surface

namespace Points
variable (P : Points K)

theorem tangent : P.h*(P.R*P.a-P.R*P.b)/(P.w-P.R*P.b)^2*P.Y
    =(1-P.R)*P.v := by
  have hn := P.avoid
  have hw := P.chart
  unfold v
  field_simp

end Points
end Trig
