import FirstPoleHorizontalDSum

/-! The sixth quotient at the final scale. Multiplication by e q / ρ² gives a contradiction without dividing by the retained cubic term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7500000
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

include B C T

theorem d_sixth_pair :
    R*(E/2-3*Z)=0 := by
  have l := (linear_values g s (read_unit s.nd A) b).1
  obtain ⟨_,n,_,e⟩ := d_inverse g s b u y
  have q : reads A (w.α⁻¹*w.q/ρ) 0 := carry (e.mul T) (by field_simp [s.nd]) (by ring)
  have x := (d_x g s b u y).1
  have k := (d_weight_k g s b u y T).1
  have F := (d_weight_rows g s b u y C T).2
  have W := d_weight_B g s b u y B C T
  have v := self_small s.d s.nd e.1
  have r := (((B.mul v).mul q).mul (reads.of_le s.c₆))
  have j := (q.mul (reads.of_le s.a₆)).add
    (div_read ((q.mul x).sub F) s.a (by norm_num))
  have t := (r.sub (B.mul j)).sub (W.mul q)
  have i := t.add (T.mul (k.sub (l.mul F)))
  have m : w.a≠0 := proper s.a (by norm_num)
  have h := compare_read i (zerov A) (by
    have id₀ := inv_six g n
    rw [←zero_mul (w.α⁻¹*w.q/ρ^2),id₀]
    unfold errX errK
    field_simp [s.nd,s.nq,m])
  linear_combination h

theorem d_impossible_at_scale (hit : E≠0 ∨ R≠0 ∨ Z≠0) : False := by
  obtain ⟨_,_,nr,k⟩ := d_ratio g s b u y B C T hit
  have t := (mul_eq_zero.mp (d_sixth_pair g s b u y B C T)).resolve_left nr
  apply k
  linear_combination 2*t

#print axioms d_sixth_pair
#print axioms d_impossible_at_scale
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
