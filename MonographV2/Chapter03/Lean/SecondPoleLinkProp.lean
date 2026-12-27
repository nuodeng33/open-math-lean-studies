import SecondPoleLinkPropScalar

/-! The proportional system is read off the two actual columns and the
mixed row of the four-color map. The independent case is kept separate. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

/-- An actual proportional pair cannot occur in the double-lost incidence.
No rank-one hypothesis on the common direction matrix is used. -/
theorem pair_impossible (z : QuarterRank.Source E) (hj : jointRows z)
    (hm : z 23 ≠ 0) (hi : z 15 ≠ 0)
    (hn : z 16*z 23=z 15*z 24) (hf : z 17*z 23=z 15*z 25) : False := by
  let w := oddScale (z 23)⁻¹ z
  have hw : ZeroRows w := zeroRows_oddScale _ z hj.2.1
  have hm' : w 23 = 1 := inv_mul_cancel₀ hm
  have hi' : w 15 ≠ 0 := hi
  have hy : AlgebraicIndependent ℚ (baseOut w) := by
    rw [show baseOut w=baseOut z from baseOut_scale _ _,baseOut_original]
    exact hj.1
  have hcol : w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
      w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧
      w 18=w 15*head26 w ∧ w 19=w 15*head27 w :=
    pair_columns z hj.2.2.1 hm hi hn hf
  exact pair_normalized w hy hw hm' hi' hcol

theorem joint_independent (z : QuarterRank.Source E) (hj : jointRows z) :
    z 16*z 23 ≠ z 15*z 24 ∨ z 17*z 23 ≠ z 15*z 25 := by
  by_contra h
  have hn := not_not.mp (not_or.mp h).1
  have hf := not_not.mp (not_or.mp h).2
  obtain ⟨ha,hb,hm|hi⟩ := joint_leading z hj
  · have hi : z 15 ≠ 0 := by
      intro hh
      rw [hh,zero_mul] at hn
      exact (hb.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp hn).resolve_right hm)
    exact pair_impossible z hj hm hi hn hf
  have hm : z 23 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hn
    exact (ha.resolve_left (not_not.mpr hh)) ((mul_eq_zero.mp hn.symm).resolve_left hi)
  exact pair_impossible z hj hm hi hn hf

#print axioms pair_impossible
#print axioms joint_independent
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


