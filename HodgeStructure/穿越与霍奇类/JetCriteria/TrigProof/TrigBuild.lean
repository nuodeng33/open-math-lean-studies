import TrigSecond
import TrigSurface

namespace Trig

variable {K : Type*} [Field K]

structure Source (K : Type*) [Field K] where
  z : K
  δ : K
  τ : K
  a : K
  b : K
  c : K
  A : K
  B : K
  D : K
  j : K
  omega : z^2 + z + 1 = 0
  equation : cubic (a+b+c) (a+z*b+z^2*c) (a+z^2*b+z*c) δ τ = 0
  root : j^2=(-3)
  first : A^3=(1-δ)^3-τ
  second : B^3=(1-z^2*δ)^3-τ
  third : D^3=(1-z*δ)^3-τ
  openA : A ≠ 0
  openB : B ≠ 0
  affine : A*a+B*b+(1-δ^3-τ)*c/(A*B) ≠ 0

namespace Source
variable (S : Source K)
noncomputable def f := S.A*S.a+S.B*S.b+(1-S.δ^3-S.τ)*S.c/(S.A*S.B)

theorem scale {p q r d t u : K} (hp : cubic p q r d t=0) :
    cubic (p/u) (q/u) (r/u) d t=0 := by
  calc
    _ = cubic p q r d t/u^3 := by unfold cubic; simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [hp,zero_div]

noncomputable def chart : First K where
  z := S.z
  δ := S.δ
  τ := S.τ
  a := S.a/S.f
  b := S.b/S.f
  c := S.c/S.f
  A := S.A
  B := S.B
  D := S.D
  ξ := S.c/(S.A*S.B*S.f)
  Z := S.j * (S.A*S.a/S.f-S.B*S.b/S.f)
  omega := S.omega
  equation := by
    simp only [← mul_div_assoc,← add_div]
    exact scale S.equation
  first := S.first
  second := S.second
  third := S.third
  normalize := by
    have hf : S.f ≠ 0 := S.affine
    have ha := S.openA
    have hb := S.openB
    field_simp
    unfold f
    field_simp
    ring
  cCoord := by
    have hf : S.f ≠ 0 := S.affine
    have ha := S.openA
    have hb := S.openB
    field_simp
  ZCoord := by rw [mul_pow,S.root,← mul_div_assoc,← mul_div_assoc]

end Source

structure Raw (K : Type*) [Field K] where
  x : K
  y : K
  t : K
  s : K
  l : K
  p : K
  openY : 1-y ≠ 0
  openT : t ≠ 0
  openP : p ≠ 0
  openS : s ≠ 0
  openM : s-l ≠ 0
  openA : s+l ≠ 0
  quadratic : x*(1-y)^2 = -4*y
  equation : p*(1-l^2)*(1-s^2)=x
  product : s*l=t*(1-p)

namespace Raw
noncomputable def chart [CharZero K] (S : Raw K) : Second K where
  x := S.x
  y := S.y
  t := S.t
  s := S.s
  l := S.l
  p := S.p
  ξ := S.p⁻¹ / (-3*((1-S.y)*S.t))
  Z := (S.p⁻¹*(S.s-S.l))/S.t
  openT := S.openT
  openP := S.openP
  openS := S.openS
  openM := S.openM
  openA := S.openA
  quadratic := S.quadratic
  equation := S.equation
  product := S.product
  xiCoord := by field_simp [S.openY,S.openT]
  zCoord := by field_simp [S.openT]

end Raw
end Trig
