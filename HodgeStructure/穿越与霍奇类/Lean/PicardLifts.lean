import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the line-lifting obstruction in the double-plane family.
The geometric reduction to the coefficient equations and the formal group
interpretation are separate. No domain or characteristic assumption on R. -/
set_option autoImplicit false
namespace PicardLifts

section Ninth
variable {R : Type} [CommRing R]

theorem residual (u X W : R) :
    X^5*((u*X-u^5*W)-u*X)+(u*X-u^5*W)^5*W =
      u^9*(-5*X^4*W^2 + 10*u^4*X^3*W^3 - 10*u^8*X^2*W^4 +
            5*u^12*X*W^5 - u^16*W^6) := by
  ring

theorem mod_nine (u X W z c : R) (hu : u^9=0) (hz : z^2= -c) :
    (z*W^3)^2 + X^5*((u*X-u^5*W)-u*X)+(u*X-u^5*W)^5*W + c*W^6 = 0 := by
  rw [add_assoc _ (X^5*_) _,residual,hu]
  linear_combination W^6*hz

theorem fifth (u x y a v : R) (hi : v*a=1) (h : a*x + u^5*y=0) :
    u^5 ∣ x := by
  refine ⟨-v*y,?_⟩
  linear_combination v*h - x*hi

theorem vanishing {u x y : R} (hu : u^10=0) (hx : u^5 ∣ x) (hy : u^5 ∣ y) :
    x*y=0 := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨d,rfl⟩ := hy
  linear_combination b*d*hu

/-- Coefficients of X W^5, ..., X^6. Even the W^6 condition is unnecessary. -/
def Coeffs (u l b z₀ z₁ z₂ z₃ : R) : Prop :=
  2*z₀*z₁+5*l*b^4=0 ∧
  2*z₀*z₂+z₁^2+10*l^2*b^3=0 ∧
  2*z₀*z₃+2*z₁*z₂+10*l^3*b^2=0 ∧
  2*z₁*z₃+z₂^2+5*l^4*b=0 ∧
  2*z₂*z₃+b+l^5=0 ∧
  z₃^2+l-u=0

theorem order_nine (u l b z₀ z₁ z₂ z₃ v : R)
    (hu : u^10=0) (hl : u ∣ l) (hb : u ∣ b) (hi : v*(2*z₀)=1)
    (eqs : Coeffs u l b z₀ z₁ z₂ z₃) : 5*u^9=0 := by
  obtain ⟨L,rfl⟩ := hl
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := eqs
  have t₁ : u^5 ∣ z₁ := by
    apply fifth u z₁ (5*L*B^4) _ v hi
    linear_combination h₁
  have t₂ : u^5 ∣ z₂ := by
    apply fifth u z₂ (10*L^2*B^3) _ v hi
    linear_combination h₂ - vanishing hu t₁ t₁
  have t₃ : u^5 ∣ z₃ := by
    apply fifth u z₃ (10*L^3*B^2) _ v hi
    linear_combination h₃ - 2*vanishing hu t₁ t₂
  have hL : u*L=u := by linear_combination h₆ - vanishing hu t₃ t₃
  rw [hL] at h₄ h₅
  have hB : u*B = -u^5 := by linear_combination h₅ - 2*vanishing hu t₂ t₃
  rw [hB] at h₄
  linear_combination -h₄ + 2*vanishing hu t₁ t₃ + vanishing hu t₂ t₂

theorem no_lift (u z₀ v : R) (hu : u^10=0) (ht : 5*u^9≠0)
    (hi : v*(2*z₀)=1) :
    ¬ ∃ l b z₁ z₂ z₃ : R, u ∣ l ∧ u ∣ b ∧ Coeffs u l b z₀ z₁ z₂ z₃ := by
  rintro ⟨l,b,z₁,z₂,z₃,hl,hb,h⟩
  exact ht (order_nine u l b z₀ z₁ z₂ z₃ v hu hl hb hi h)

end Ninth

def weight (q j : ℕ) : ℕ → ℕ
  | 0 => 9
  | r+1 => q * weight q j r + j

theorem layers (q j a : ℕ) (h : 9*q+j=9+25*a) (r : ℕ) :
    weight q j (r+1) = weight q j r + 25*(a*q^r) := by
  induction r with
  | zero => simpa [weight,mul_comm q 9] using h
  | succ r ih =>
    change q * weight q j (r+1) + j = weight q j (r+1) + _
    conv => lhs; rw [ih]
    conv => rhs; rw [weight]
    ring

theorem prime_twenty_three (r : ℕ) :
    weight 23 2 (r+1) = weight 23 2 r + 25*(8*23^r) :=
  layers 23 2 8 (by decide) r

end PicardLifts
