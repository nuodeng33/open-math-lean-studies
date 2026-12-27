import FirstPoleHorizontalDScale

/-! The retained cubic contributes to both high rows. Read the weighted difference first, then the mixed coefficient without discarding either contribution. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7300000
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

theorem d_weight_D :
    reads A (w.α⁻¹*w.D/ρ) (E*L-775*R/576) := by
  have a := read_unit s.nd A
  have l : reads A (w.l/w.d) 3 :=
    carry (linear_values g s a b).1 rfl (by ring)
  have c := (d_weight_controls g s b u y T s.ej).1
  have f := (d_weight_rows g s b u y C T).2
  obtain ⟨j,p,_⟩ := d_weight_p g s b u y B C T
  have t := div_read (((num5 A).mul C).mul (third_read l)) (num256 A) (by norm_num)
  have v := (l.mul (div_read f (num2 A) (by norm_num))).add t
  have e := div_read ((num3 A).mul l) (num4 A) (by norm_num)
  have z : reads A (w.α⁻¹*w.D/ρ*(3*(w.l/w.d)/4))
      ((3*(E*L)/4-R)+2*(3*(E*L)/4)-0-(3*(R/2)+5*R*3^3/256)) := by
    apply carry (((p.add j.twice).sub c).sub v) _ rfl
    unfold highJ
    field_simp [s.nd]
    ring
  exact carry (remove z e (by norm_num)) rfl (by ring)

theorem d_weight_B :
    reads A (w.α⁻¹*w.b₆/ρ) (E*L+103*R/72) := by
  have l := (linear_values g s (read_unit s.nd A) b).1
  have k := (d_weight_k g s b u y T).1
  have c := (d_weight_controls g s b u y T s.eb).2
  have z := d_weight_D g s b u y B C T
  have f := (d_weight_rows g s b u y C T).2
  have v := div_read (((num15 A).mul C).mul (square_read l)) (num64 A) (by norm_num)
  have h := (((c.add z).add (f.mul (s.n₅.sub (onev A)))).sub
    ((k.mul s.d).mul (reads.of_le s.r₆))).add v
  apply carry h
  · unfold highB
    field_simp [s.nd]
    ring
  ring

theorem d_weight_mixed :
    reads A (w.α⁻¹*(w.b₃-w.d*w.b₆)/(w.d*ρ)) (2*(E*L)-17*R/36) := by
  have B₀ := d_weight_B g s b u y B C T
  have l := (linear_values g s (read_unit s.nd A) b).1
  obtain ⟨k,h⟩ := d_weight_k g s b u y T
  obtain ⟨m,f⟩ := d_weight_rows g s b u y C T
  have t := ((k.add (l.mul f)).sub m).mul s.n₅
  have v := (((l.sub (onev A)).mul B₀).sub t).sub (h.mul (reads.of_le s.r₃))
  apply carry v
  · rw [g.b]
    field_simp [s.nd]
    ring
  ring

#print axioms d_weight_D
#print axioms d_weight_B
#print axioms d_weight_mixed
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
