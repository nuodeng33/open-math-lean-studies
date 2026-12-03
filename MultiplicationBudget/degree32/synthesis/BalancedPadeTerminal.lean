import Mathlib.Tactic

namespace MF25.BalancedPadeTerminal

variable {K : Type*} [Field K] [CharZero K]

/-- Eliminate the common constant readout without division by a low coordinate. -/
theorem eliminate_constant {u v a y z c k b h₁₀ h₉ : K}
    (hx : h₁₀+b*z^2+3*y^2/2-u*a^2+k*a*y+2*y*c=0)
    (hy : h₉+3*y^2/2+2*y*z-v*a^2+k*a*z+2*z*c=0) :
    z*(h₁₀+b*z^2+3*y^2/2-u*a^2)-y*(h₉+3*y^2/2+2*y*z-v*a^2)=0 := by
  linear_combination z*hx-y*hy

/-- The affine angular compatibility maps to a plane cubic on the conic. -/
theorem conic_cubic {u v a y z b h₁₀ h₉ : K}
    (h : z*(h₁₀+b*z^2+3*y^2/2-u*a^2)-y*(h₉+3*y^2/2+2*y*z-v*a^2)=0) :
    let p:=a*y
    let q:=a*z
    let d:=y*z
    let j:=a^2
    b*d*q^3-3*d*p^3/2+h₁₀*p*q^2-(h₉+d/2)*p^2*q+d*(v*p-u*q)*j^2=0 := by
  dsimp
  linear_combination y*z*a^3*h

omit [CharZero K] in
/-- This splitting identity uses only the two equations of the conic. -/
theorem split_conic {u v d D H p q j : K}
    (hprod : p*q=d*j) (hplane : D*j=2*v*p+2*u*q-H) :
    (D*p-2*d*u)*(D*q-2*d*v)=d*(4*d*u*v-D*H) := by
  linear_combination D^2*hprod+d*D*hplane

omit [CharZero K] in
/-- The common scalar of two signed equations may vanish. -/
theorem cross_low_rows {a X L₁ L₂ Q₁ Q₂ : K}
    (h₁ : a*X*L₁+Q₁=0) (h₂ : a*X*L₂+Q₂=0) :
    Q₁*L₂-Q₂*L₁=0 := by
  linear_combination L₂*h₁-L₁*h₂

omit [CharZero K] in
/-- Specialized resultant, retaining a vanishing leading coefficient. -/
theorem cubic_test {a f e c₀ c₁ c₂ c₃ : K}
    (h : f*a^2+e=0) (g : c₀+c₁*a+c₂*a^2+c₃*a^3=0) :
    f*(c₀*f-c₂*e)^2+e*(c₁*f-c₃*e)^2=0 := by
  have he : e=-(f*a^2) := by linear_combination h
  rw [he]
  linear_combination (f^3*(c₀-c₁*a+c₂*a^2-c₃*a^3))*g

omit [CharZero K] in
/-- In the D=0 chart the cleared ternary cubic is identically zero.
No assumption on the other conic parameter is needed. -/
theorem zero_D_cubic (D d u v b h₉ h₁₀ j p q : K) (hD : D=0) :
    b*d*(D*q)^3-3*d*(D*p)^3/2+h₁₀*(D*p)*(D*q)^2
      -(h₉+d/2)*(D*p)^2*(D*q)+d*(v*(D*p)-u*(D*q))*j^2=0 := by simp [hD]

omit [CharZero K] in
/-- After clearing one Laurent parameter the four homogeneous coordinates
all vanish at ξ=0 if τ=0. Hence any two cubic pullbacks share this root. -/
theorem zero_tau_basepoint (D d u v H τ : K) (hτ : τ=0) :
    let x := (0:K)
    D^2*x=0 ∧ D*(x^2+2*d*u*x)=0 ∧ D*(τ+2*d*v*x)=0 ∧
      2*v*x^2+(8*d*u*v-D*H)*x+2*u*τ=0 := by simp [hτ]

#print axioms zero_D_cubic
#print axioms zero_tau_basepoint
/-- The fundamental equality for a number field of odd degree forces a local
factor with both odd ramification index and odd residual degree. -/
theorem odd_local_factor {ι : Type*} (places : Finset ι) (e f : ι → ℕ)
    (h : Odd (∑ i ∈ places, e i * f i)) :
    ∃ i ∈ places, Odd (e i) ∧ Odd (f i) := by
  by_contra hn
  apply (Nat.not_even_iff_odd.mpr h)
  apply Finset.even_sum
  intro i hi
  apply Nat.not_odd_iff_even.mp
  intro hp
  exact hn ⟨i, hi, Nat.odd_mul.mp hp⟩

#print axioms odd_local_factor
#print axioms eliminate_constant
#print axioms conic_cubic
#print axioms split_conic
#print axioms cross_low_rows
#print axioms cubic_test
end MF25.BalancedPadeTerminal
