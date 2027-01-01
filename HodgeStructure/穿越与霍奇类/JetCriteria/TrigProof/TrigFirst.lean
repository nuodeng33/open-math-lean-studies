import TrigHesse

namespace Trig

variable {K : Type*} [CommRing K]

def target (Z ξ y τ : K) := Z^2=(1-3*(1-y-τ)*ξ)^2-108*y*τ*ξ^3

structure First (K : Type*) [CommRing K] where
  z : K
  δ : K
  τ : K
  a : K
  b : K
  c : K
  A : K
  B : K
  D : K
  ξ : K
  Z : K
  omega : z^2 + z + 1 = 0
  equation : cubic (a+b+c) (a+z*b+z^2*c) (a+z^2*b+z*c) δ τ = 0
  first : A^3=(1-δ)^3-τ
  second : B^3=(1-z^2*δ)^3-τ
  third : D^3=(1-z*δ)^3-τ
  normalize : A*a+B*b=1-(1-δ^3-τ)*ξ
  cCoord : c=A*B*ξ
  ZCoord : Z^2=(-3)*(A*a-B*b)^2

namespace First
variable (X : First K)

theorem product : (X.A*X.B*X.D)^3=(1-X.δ^3-X.τ)^3-27*X.δ^3*X.τ := by
  rw [mul_pow,mul_pow,X.first,X.second,X.third,mul_right_comm,constant_product X.omega]

theorem plane :
    hesse X.a X.b X.c (X.A^3) (X.B^3) (X.D^3) (1-X.δ^3-X.τ)=0 := by
  rw [X.first,X.second,X.third,← fourier X.omega]
  exact X.equation

theorem normalized :
    3*(X.A*X.a)*(X.B*X.b)=(1-(1-X.δ^3-X.τ)*X.ξ)^3+
        (X.A*X.B*X.D)^3*X.ξ^3 := by
  have hp := X.plane
  unfold hesse at hp
  rw [X.cCoord] at hp
  rw [← X.normalize]
  linear_combination -hp - 3*(X.A*X.a)*(X.B*X.b)*X.normalize

theorem maps : target X.Z X.ξ (X.δ^3) X.τ := by
  have he := X.normalized
  rw [X.product] at he
  unfold target
  rw [X.ZCoord]
  linear_combination 4*he - 3*(X.A*X.a+X.B*X.b+1-(1-X.δ^3-X.τ)*X.ξ)*X.normalize

end First
end Trig
