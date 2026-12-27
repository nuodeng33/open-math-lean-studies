import FirstPoleHorizontalDValues
import FirstPoleHorizontalLimit

/-! Normalize by a common multiple of qd, the square of the inverse multiplier, and its product with the retained cubic term. No dominance assumption enters this identity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6500000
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

theorem d_weight_controls {x : K} (p : Controlled A w.h (w.k*w.l) x) :
    reads A (w.α⁻¹*x/(w.d*ρ)) 0 ∧ reads A (w.α⁻¹*x/ρ) 0 := by
  obtain ⟨k,_,h⟩ := d_next g s b u y
  have l := (linear_values g s (read_unit s.nd A) b).1
  have v := (d_inverse g s b u y).2.2.2
  have e : reads A w.α⁻¹ 0 := self_small s.d s.nd v.1
  obtain ⟨r,t,hr,ht,i⟩ := p
  have m := (h.mul (reads.of_le hr)).add ((k.mul l).mul (reads.of_le ht))
  have w₀ : reads A (w.α⁻¹*x/(w.d*ρ)) 0 := by
    apply carry ((e.mul T).mul m)
    · rw [i]
      field_simp [s.nd,s.nq]
    ring
  exact ⟨w₀,carry (w₀.mul s.d) (by field_simp [s.nd]) (by ring)⟩

theorem d_weight_k :
    reads A (w.α⁻¹*w.k/(w.d*ρ)) 0 ∧ reads A (w.α⁻¹*w.h/(w.d*ρ)) 0 := by
  obtain ⟨k,_,h⟩ := d_next g s b u y
  have v := (d_inverse g s b u y).2.2.2
  have a₀ := ((v.mul T).mul k)
  have e := self_small s.d s.nd v.1
  have h₀ := ((e.mul T).mul h)
  exact ⟨carry a₀ (by field_simp [s.nd,s.nq]) (by ring),
    carry h₀ (by field_simp [s.nd,s.nq]) (by ring)⟩

include C
theorem d_weight_rows :
    reads A (w.α⁻¹*w.m/(w.d*ρ)) R ∧ reads A (w.α⁻¹*w.f/ρ) R := by
  have m := (d_next g s b u y).2.1
  have f := (d_x g s b u y).2
  have v := (d_inverse g s b u y).2.2.2
  have e := v.mul T
  exact ⟨carry ((e.mul m).add C) (by field_simp [s.nd,s.nq];ring) (by ring),
    carry ((e.mul f).add C) (by field_simp [s.nd,s.nq];ring) (by ring)⟩

include B
theorem d_weight_p :
    reads A (w.α⁻¹*w.j/(w.d*ρ)) (3*(E*L)/4) ∧
    reads A (w.α⁻¹*w.p/(w.d*ρ)) (3*(E*L)/4-R) ∧
    3*(E*L)/4-R=Z*L := by
  obtain ⟨_,n,r,_⟩ := d_inverse g s b u y
  have m := (d_weight_rows g s b u y C T).1
  have h := (d_next g s b u y).2.2
  have j : reads A (w.α⁻¹*w.j/(w.d*ρ)) (3*(E*L)/4) :=
    carry (B.mul r) (by rw [inv_j g n];ring) (by ring)
  have p := j.sub m
  have p₀ : reads A (w.α⁻¹*w.p/(w.d*ρ)) (3*(E*L)/4-R) :=
    carry p (by unfold Point.m;ring) rfl
  refine ⟨j,p₀,compare_read p₀ (T.mul h) ?_⟩
  rw [←inv_h g n]
  field_simp [s.nq,s.nd]

#print axioms d_weight_controls
#print axioms d_weight_k
#print axioms d_weight_rows
#print axioms d_weight_p
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
