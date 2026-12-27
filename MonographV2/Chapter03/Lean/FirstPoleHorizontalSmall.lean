import FirstPoleHorizontalSeries
import FirstPoleHorizontalLarge
import FirstPoleHorizontalBound

/-! A single bound for the final difference on both charts. Only the chart with q as denominator requires the two exact quotient equations. -/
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
variable [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

variable {d F : ResidueField A}
variable (a : reads A (w.d/w.q) d) (u : reads A (w.f/w.q) F)

include g s a u

theorem q_lower :
    reads A (w.p/w.q^2) (2*d^2*F+2*d*(-2*F/3+(3*d+2)*L/4)) ∧
    A.valuation (w.j/w.q^2)≤1 := by
  have b := read_unit s.nq A
  have t := eleventh_value g s a b s.nq s.q u
  have p : reads A (w.p/w.q^2) (2*d^2*F+2*d*(-2*F/3+(3*d+2)*L/4)) :=
    carry t (by field_simp [s.nq]) (by ring)
  have m := (second_values g s a b s.nq s.q u).2.2.1
  have j := p.add m
  refine ⟨p,?_⟩
  convert j.1 using 2
  unfold Point.m
  ring

theorem large_q_impossible [CharZero K] (nD : w.D≠0) (t : reads A (w.q/w.D) 0) : False := by
  obtain ⟨e,h⟩ := large_q g s a u nD t
  obtain ⟨p,j⟩ := q_lower g s a u
  have y := remove (show reads A (w.α*w.D*(w.h/(w.q^2*w.D)))
      (2*d^2*F+2*d*(-2*F/3+(3*d+2)*L/4)) from
      carry p (by rw [←g.p];field_simp [nD]) rfl) h (by norm_num)
  have v : reads A (w.α*w.q) 0 := carry (y.mul t) (by field_simp [nD]) (by ring)
  have n : reads A (w.n/w.q) 0 :=
    carry (v.mul (reads.of_le j)) (by rw [←g.j];field_simp [s.nq]) (by ring)
  have r := read_eq (norm_N g s a (read_unit s.nq A) s.nq s.q u) n
  rw [e] at r
  have z : F=0 := by linear_combination -3*r/2
  apply q_obstruction g s a u v
  apply carry y rfl
  rw [z,e]
  ring

theorem difference_q [CharZero K] : A.valuation (w.D/w.q)≤1 := by
  rw [map_div₀]
  apply (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr s.nq))).mpr
  by_contra! h
  exact large_q_impossible g s a u (A.valuation.ne_zero_iff.mp (zero_le.trans_lt h).ne')
    (ratio_tiny h)

#print axioms q_lower
#print axioms large_q_impossible
#print axioms difference_q
end

section
variable {w : Point K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)]
variable {f D L U : ResidueField A} {ρ : K}
variable (g : w.Equations) (s : w.Limits A f D L U)

include g s

theorem difference_d (b : reads A (w.q/w.d) 0) :
    A.valuation (w.D/w.d)≤1 := by
  have u := reads.of_le (sixth_bounded g s (read_unit s.nd A) b)
  rw [map_div₀]
  apply (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr s.nd))).mpr
  by_contra! h
  exact large_d g s b u (A.valuation.ne_zero_iff.mp (zero_le.trans_lt h).ne') (ratio_tiny h)

theorem inverse_q {d : ResidueField A} (a : reads A (w.d/w.q) d) :
    1<A.valuation w.α ∧ A.valuation (w.α⁻¹/w.q)≤1 := by
  have u := reads.of_le (sixth_bounded g s a (read_unit s.nq A))
  have y := difference_q g s a u
  have t : 1≤A.valuation (w.α*w.q) := by
    by_contra! h
    have z := reads.of_lt h
    apply q_obstruction g s a u z
    exact carry (z.mul (reads.of_le y)) (by field_simp [s.nq]) (by ring)
  rw [map_mul] at t
  have v : 1<A.valuation w.α := by
    by_contra! k
    exact (not_lt.mpr t) (calc
      A.valuation w.α*A.valuation w.q ≤ 1*A.valuation w.q := mul_le_mul_of_nonneg_right k zero_le
      _ = A.valuation w.q := one_mul _
      _ < 1 := cut_zero s.q)
  refine ⟨v,?_⟩
  have e : w.α⁻¹/w.q=(w.α*w.q)⁻¹ := by
    have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans v).ne'
    field_simp [n,s.nq]
  rw [e,map_inv₀,map_mul]
  exact inv_le_one_of_one_le₀ t

#print axioms difference_d
#print axioms inverse_q
end
end Point

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
