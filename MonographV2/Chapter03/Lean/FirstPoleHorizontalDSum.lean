import FirstPoleHorizontalDWeighted

/-! Subtract d times the sixth quotient from the third. Its cubic and linear contributions have limits determined before the final common normalization. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 8300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
namespace Point

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable (b : reads A (w.q/w.d) 0) (u : reads A (w.f/w.d) 0) (y : reads A (w.D/w.d) 0)
include g s b u y

variable {E R Z : ResidueField A}
variable (B : reads A ((w.α⁻¹)^2/ρ) E) (C : reads A (w.α⁻¹*(w.v*w.d^2)/ρ) R)
variable (T : reads A (w.q*w.d/ρ) Z)

include T
theorem d_weight_cubic :
    reads A (((2*w.k*w.l-w.h-w.m*w.l)-w.d*w.errK)/(w.d*ρ)) (-17*(Z*L)/4) := by
  have l := (linear_values g s (read_unit s.nd A) b).1
  obtain ⟨k,_,h⟩ := d_next g s b u y
  have a := d_difference g s b u y
  have v := (((k.mul l).sub h).sub k).add (a.mul l)
  apply carry (T.mul v)
  · unfold errK
    field_simp [s.nq,s.nd]
    ring
  ring

include B C
theorem d_second_relation :
    -17*(Z*L)/4+29*(E*L)/24+17*R/36=0 := by
  have v := d_weight_cubic g s b u y T
  have j := d_weight_mixed g s b u y B C T
  have k := (d_adjusted g s b u y).2
  obtain ⟨_,n,_,e⟩ := d_inverse g s b u y
  have h := (B.mul e).mul ((reads.of_le s.c₃).sub (s.d.mul (reads.of_le s.c₆)))
  have l := B.mul (k.add y)
  have o := ((h.sub l).sub j).add v
  have eq := compare_read o (zerov A) (by
    linear_combination (w.d*inv_six g n-inv_three g n)/(w.d*ρ))
  linear_combination eq

theorem d_ratio (hit : E≠0 ∨ R≠0 ∨ Z≠0) :
    Z≠0 ∧ E≠0 ∧ R≠0 ∧ E≠6*Z := by
  have a := (d_weight_p g s b u y B C T).2.2
  have h := d_second_relation g s b u y B C T
  have nz := (d_inverse g s b u y).1
  have p : E*L≠0 ∨ R≠0 ∨ Z*L≠0 := by
    rcases hit with k|k|k
    · exact Or.inl (mul_ne_zero k nz)
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr (mul_ne_zero k nz))
  obtain ⟨d,q,r,t⟩ := last_obstruction a h p
  refine ⟨left_ne_zero_of_mul d,left_ne_zero_of_mul q,r,?_⟩
  intro m
  apply t
  rw [m,mul_assoc]

#print axioms d_weight_cubic
#print axioms d_second_relation
#print axioms d_ratio
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
