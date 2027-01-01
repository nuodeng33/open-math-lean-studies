import TrigFirst
import Mathlib.Tactic.FieldSimp

namespace Trig

variable {K : Type*} [Field K]

structure Second (K : Type*) [Field K] where
  x : K
  y : K
  t : K
  s : K
  l : K
  p : K
  ξ : K
  Z : K
  openT : t ≠ 0
  openP : p ≠ 0
  openS : s ≠ 0
  openM : s-l ≠ 0
  openA : s+l ≠ 0
  quadratic : x*(1-y)^2 = -4*y
  equation : p*(1-l^2)*(1-s^2)=x
  product : s*l=t*(1-p)
  xiCoord : p⁻¹=-3*((1-y)*t)*ξ
  zCoord : t*Z=p⁻¹*(s-l)

namespace Second

variable (S : Second K)

theorem radical : (S.s-S.l)^2=(1-S.t*(1-S.p))^2-S.x/S.p ∧
    (S.s+S.l)^2=(1+S.t*(1-S.p))^2-S.x/S.p := by
  have he : S.x/S.p=(1-S.l^2)*(1-S.s^2) := by
    rw [← S.equation]
    field_simp [S.openP]
  rw [he,← S.product]
  constructor <;> ring

theorem cubic :
    (S.t*S.Z)^2=((1-S.t)*S.p⁻¹+S.t)^2-S.x*(S.p⁻¹)^3 := by
  have hn := S.openP
  rw [S.zCoord,mul_pow,S.radical.1]
  field_simp
  ring

theorem maps : target S.Z S.ξ S.y ((1-S.y)*S.t) := by
  have he := S.cubic
  rw [S.xiCoord] at he
  unfold target
  apply mul_left_cancel₀ (pow_ne_zero 2 S.openT)
  linear_combination he + 27*(1-S.y)*S.t^3*S.ξ^3*S.quadratic

theorem difference [CharZero K] :
    2*S.s*S.l/(S.s*(S.s^2-S.l^2))=1/(S.s-S.l)-1/(S.s+S.l) := by
  have hn := S.openS
  have hm := S.openM
  have ha := S.openA
  rw [sq_sub_sq]
  field_simp
  ring

end Second
end Trig
