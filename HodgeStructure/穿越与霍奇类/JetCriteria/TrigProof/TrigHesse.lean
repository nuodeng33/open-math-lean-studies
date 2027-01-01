import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Trig

section
variable {K : Type*} [CommRing K]

def norm3 (a b c : K) := a^3 + b^3 + c^3 - 3*a*b*c

theorem cyclo_cube {z : K} (hz : z^2+z+1=0) : z^3 = 1 := by
  linear_combination (z-1)*hz

theorem cyclo_pair {z : K} (hz : z^2+z+1=0) (a b c : K) :
    (a+z*b+z^2*c)*(a+z^2*b+z*c) = a^2+b^2+c^2-a*b-a*c-b*c := by
  have hs := cyclo_cube hz
  linear_combination (a*b+a*c+b*c)*hz + (b^2+c^2+z*b*c)*hs

theorem norm_expand {z : K} (hz : z^2+z+1=0) (a b c : K) :
    (a+b+c)*(a+z*b+z^2*c)*(a+z^2*b+z*c) = norm3 a b c := by
  rw [mul_assoc,cyclo_pair hz]
  unfold norm3
  ring

theorem constant_product {z : K} (hz : z^2+z+1=0) (δ τ : K) :
    ((1-δ)^3-τ)*((1-z*δ)^3-τ)*((1-z^2*δ)^3-τ)
         = (1-δ^3-τ)^3-27*δ^3*τ := by
  let d := 1-δ^3-τ
  have hs := cyclo_cube hz
  have ha : (1-δ)^3-τ = d + (-3*δ) + 3*δ^2 := by dsimp [d]; ring
  have hb : (1-z*δ)^3-τ = d + z*(-3*δ) + z^2*(3*δ^2) := by
    dsimp [d]
    linear_combination (-δ^3)*hs
  have hc : (1-z^2*δ)^3-τ = d + z^2*(-3*δ) + z*(3*δ^2) := by
    dsimp [d]
    linear_combination (3*z*δ^2-δ^3*(z^3+1))*hs
  rw [ha,hb,hc,norm_expand hz]
  unfold norm3
  dsimp [d]
  ring


def cubic (p q r δ τ : K) := (q-δ*p)*(r-δ*q)*(p-δ*r)-τ*p*q*r

def hesse (p q r A B D d : K) := A*p^3+B*q^3+D*r^3-3*d*p*q*r

theorem factor_cube {z : K} (hz : z^3=1) (δ : K) :
    (z-δ)^3=(1-z^2*δ)^3 := by
  calc
    _ = (z*(1-z^2*δ))^3 := by
      congr 1
      linear_combination δ*hz
    _ = _ := by rw [mul_pow,hz,one_mul]

theorem fourier {z : K} (hz : z^2+z+1=0) (δ τ a b c : K) :
    cubic (a+b+c) (a+z*b+z^2*c) (a+z^2*b+z*c) δ τ =
    hesse a b c ((1-δ)^3-τ) ((1-z^2*δ)^3-τ) ((1-z*δ)^3-τ) (1-δ^3-τ) := by
  have hs := cyclo_cube hz
  have ht : (z^2)^3=1 := by rw [← pow_mul,show 2*3=3*2 by decide,pow_mul,hs,one_pow]
  have hf : (z^2-δ)^3=(1-z*δ)^3 := by
    rw [factor_cube ht,show (z^2)^2=z by linear_combination z*hs]
  have hp : (1-δ)*(z-δ)*(z^2-δ)=1-δ^3 := by
    linear_combination (δ^2-δ)*hz + (1-δ)*hs
  let A := (1-δ)*a
  let B := (z-δ)*b
  let D := (z^2-δ)*c
  have h₀ : (a+z*b+z^2*c)-δ*(a+b+c) = A+B+D := by dsimp [A,B,D]; ring
  have h₁ : (a+z^2*b+z*c)-δ*(a+z*b+z^2*c) = A+z*B+z^2*D := by
    dsimp [A,B,D]
    linear_combination (-z*c)*hs
  have h₂ : (a+b+c)-δ*(a+z^2*b+z*c) = A+z^2*B+z*D := by
    dsimp [A,B,D]
    linear_combination (-(b+c))*hs
  have h₃ : A*B*D = (1-δ^3)*a*b*c := by
    dsimp [A,B,D]
    linear_combination a*b*c*hp
  unfold cubic
  rw [h₀,h₁,h₂,norm_expand hz,show τ*(a+b+c)*(a+z*b+z^2*c)*(a+z^2*b+z*c)=
    τ*norm3 a b c by rw [← norm_expand hz]; ring]
  unfold hesse norm3
  rw [show 3*A*B*D=3*(A*B*D) by ring,h₃]
  dsimp [A,B,D]
  rw [mul_pow,mul_pow,mul_pow,factor_cube hs,hf]
  ring

end
end Trig
