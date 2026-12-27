import FirstPoleHorizontalSquare

/-! The chart where q has smaller value. First the eleventh projection removes the leading sixth entry. Then the crossed equation removes the leading difference D. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5900000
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

variable (b : reads A (w.q/w.d) 0)
variable {F Δ : ResidueField A}
variable (u : reads A (w.f/w.d) F) (y : reads A (w.D/w.d) Δ)

include g s b u y

theorem d_first :
    F=0 ∧ Δ=0 ∧ reads A (w.p/w.d^2) 0 ∧ reads A (w.j/w.d^2) 0 := by
  have a := read_unit s.nd A
  have v := sum_value g s a b s.nd s.d u y
  have m := (second_values g s a b s.nd s.d u).2.2.1
  have p := div_read (v.sub m.twice) (num3 A) (by norm_num)
  have i := eleventh_value g s a b s.nd s.d u
  have l : reads A (w.p/w.d^2) ((9*(Δ+2*F/3)/4-4*F)/3) :=
    carry p (by unfold Point.m;ring) (by ring)
  have d := compare_read i (b.mul l) (by ring)
  have z : F=0 := by linear_combination d/2
  subst F
  have p₀ : reads A (w.p/w.d^2) (3*Δ/4) := carry l rfl (by ring)
  have j₀ : reads A (w.j/w.d^2) (3*Δ/4) := carry (l.add m)
    (by unfold Point.m;ring) (by ring)
  have n := norm_N g s a b s.nd s.d u
  have h := total_cubic g s a b s.nd s.d u y
  have e := cross_read p₀ j₀ n h (by
    simp only [div_mul_div_comm]
    rw [g.cross]
    ring)
  have t : Δ^2=0 := by linear_combination 16*e/9
  have w₀ := eq_zero_of_pow_eq_zero t
  subst Δ
  exact ⟨rfl,rfl,carry p₀ rfl (by ring),carry j₀ rfl (by ring)⟩

theorem d_inverse :
    L≠0 ∧ w.α≠0 ∧ reads A (w.n/w.d) (3*L/4) ∧ reads A (w.α⁻¹/w.d) 0 := by
  obtain ⟨rfl,rfl,_,j⟩ := d_first g s b u y
  have z := read_eq s.f₀ (self_small s.d s.nd u.1)
  have r := read_eq s.D₀ (self_small s.d s.nd y.1)
  have k := (s.separated z).1 r
  have n : reads A (w.n/w.d) (3*L/4) :=
    carry (norm_N g s (read_unit s.nd A) b s.nd s.d u) rfl (by ring)
  have p : 3*L/4≠0 := by exact div_ne_zero (mul_ne_zero (by norm_num) k) (by norm_num)
  have c : w.α≠0 := by
    intro e
    apply proper n p
    rw [←g.j,e,zero_mul,zero_div]
  refine ⟨k,c,n,vanish_of_product ?_ n p⟩
  apply carry j _ rfl
  rw [←g.j]
  field_simp [s.nd,c]

#print axioms d_first
#print axioms d_inverse
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
