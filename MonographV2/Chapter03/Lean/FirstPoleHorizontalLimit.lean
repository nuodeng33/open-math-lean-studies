import FirstPoleHorizontalFrame

/-! Invert the nonzero multiplier in the two quotient equations. A common nonzero residue rescales the five polynomial identities together. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

theorem scaled_last [CharZero K] (d e F Δ L : K) (nL : L≠0) :
    let b := 3*d+2
    let n := -2*F/3+b*L/4
    let j := e*n
    let p := 2*d^2*F+2*d*n
    let k := b*F+2*d*L
    let m := j-p
    e*(Δ+2*F/3)=e^2*L+2*d*L →
    p+2*j=3*b*(Δ+2*F/3)/4 →
    m=2*d*F+4*F+n+2*d*L/3 →
    e*p=4*d^2*F+2*j-p-2*d*(Δ-2*F/3-2*d*L-2*L/3) →
    0=2*e^3*L/3-e^2*(Δ-2*F/3-b*L+(k-m+b*F)/2)-
      e*(b*(Δ-F)-5*k/3+5*m/3)+2*k*b-e*p-b*m → False := by
  obtain ⟨f,rfl⟩ : ∃ f, F=f*L := ⟨F/L,(div_mul_cancel₀ F nL).symm⟩
  obtain ⟨D,rfl⟩ : ∃ D, Δ=D*L := ⟨Δ/L,(div_mul_cancel₀ Δ nL).symm⟩
  intro b n j p k m h a y t u
  dsimp only [m,k,p,j,n,b] at h a y t u
  apply Balanced.incompatible d e f D
  · apply mul_left_cancel₀ nL
    linear_combination h
  · apply mul_left_cancel₀ nL
    linear_combination a
  · apply mul_left_cancel₀ nL
    linear_combination y
  · apply mul_left_cancel₀ nL
    linear_combination t
  apply mul_left_cancel₀ nL
  linear_combination -u

section
variable {w : Point K} (g : w.Equations) (n : w.α≠0)
include g n

theorem inv_j : w.j=w.α⁻¹*w.n := by rw [←g.j,inv_mul_cancel_left₀ n]
theorem inv_h : w.h=w.α⁻¹*w.p := by rw [←g.p,inv_mul_cancel_left₀ n]

theorem inv_six :
    0=(w.α⁻¹)^3*w.c₆-(w.α⁻¹)^2*(w.a₆+w.errX/(w.a*w.q))-w.α⁻¹*w.b₆+w.errK := by
  have z := g.six
  apply (mul_left_cancel₀ (pow_ne_zero 3 n))
  rw [mul_zero,z]
  field_simp [n]

theorem inv_three :
    0=(w.α⁻¹)^3*w.c₃-(w.α⁻¹)^2*(w.a₃+w.errM/(w.a*w.q))-w.α⁻¹*w.b₃+
      (2*w.k*w.l-w.h-w.m*w.l) := by
  have z := g.three
  apply (mul_left_cancel₀ (pow_ne_zero 3 n))
  rw [mul_zero,z]
  field_simp [n]

#print axioms scaled_last
#print axioms inv_j
#print axioms inv_h
#print axioms inv_six
#print axioms inv_three
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
