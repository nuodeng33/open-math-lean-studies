import SegFact
import Mathlib.Algebra.Field.Basic

namespace KSSegre
variable {K : Type} [Field K] [CharZero K]

def leftSq (A B C D : K) := ((A*C+B*D)/2)^2
def rightSq (A B C D : K) := ((A*D-B*C)/2)^2
def signed (A B C D : K) := -(A*C+B*D)*(A*C-B*D)*(A*D+B*C)*(A*D-B*C)/16
def wt (A B : K) := (A^2+B^2)^2/8

theorem coords (A B C D : K) :
    let X := leftSq A B C D
    let Y := rightSq A B C D
    let W := signed A B C D
    let a := A*B
    let b := C*D
    let k := (X-Y)/2
    ((X*Y+k*(a*b)-W)*a = (a*b)*wt A B*b) ∧
    ((X*Y+k*(a*b)+W)*b = (a*b)*wt C D*a) ∧
    W^2 = X*Y*(Y+a*b)*(X-a*b) := by
  simp only [leftSq,rightSq,signed,wt]
  constructor
  · ring
  constructor <;> ring

omit [CharZero K] in
theorem scaleCoord (X Y k W a b p q u v : K)
    (hxy : X*Y ≠ 0) (ha : X*Y*u=a*b)
    (hw : v*(X*Y) = -W)
    (h₁ : (X*Y+k*(a*b)-W)*a = (a*b)*p*b)
    (h₂ : (X*Y+k*(a*b)+W)*b = (a*b)*q*a)
    (h₃ : W^2 = X*Y*(Y+a*b)*(X-a*b)) :
    ((1+k*u+v)*a = u*p*b) ∧
    ((1+k*u-v)*b = u*q*a) ∧
    v^2=bracket X Y u := by
  have hW : W= -(v*(X*Y)) := by rw [hw,neg_neg]
  rw [← ha, hW] at h₁ h₂ h₃
  constructor
  · apply mul_left_cancel₀ hxy
    linear_combination h₁
  constructor
  · apply mul_left_cancel₀ hxy
    linear_combination h₂
  · apply mul_left_cancel₀ (pow_ne_zero 2 hxy)
    unfold bracket
    linear_combination h₃

theorem segre (A B C D c l : K) (m : ℕ)
    (hxy : leftSq A B C D * rightSq A B C D ≠ 0)
    (ha : A*B ≠ 0) (hb : C*D ≠ 0) :
    let X := leftSq A B C D
    let Y := rightSq A B C D
    let W := signed A B C D
    base X Y ((X+Y)/2) ((X-Y)/2) l c (A*B*(C*D)) m =
      c^2*((l*(wt A B)^m-W*((A*B)^m)^2)*
           (l*(wt C D)^m+W*((C*D)^m)^2)) := by
  intro X Y W
  let u := A*B*(C*D)/(X*Y)
  let v := -W/(X*Y)
  have hu : X*Y*u=A*B*(C*D) := mul_div_cancel₀ _ hxy
  have hv : v*(X*Y) = -W := div_mul_cancel₀ _ hxy
  have hq : u ≠ 0 := div_ne_zero (mul_ne_zero ha hb) hxy
  obtain ⟨hx,hy,hz⟩ := coords A B C D
  obtain ⟨hp,hp',hj⟩ := scaleCoord X Y ((X-Y)/2) W (A*B) (C*D)
    (wt A B) (wt C D) u v hxy hu hv hx hy hz
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero m ha)
    (pow_ne_zero m hb)) (pow_ne_zero 2 (pow_ne_zero m hq)))
  exact splitFactors X Y ((X+Y)/2) ((X-Y)/2) c l u v (A*B) (C*D)
    (wt A B) (wt C D) W m (by ring) (by ring) hj hu hv hp hp'

end KSSegre
