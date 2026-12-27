import FirstPoleCubic
import FirstPoleSubring

/-! Integrality of the cubic coefficient at an actual point.
The argument keeps both free shifts, does not bound the quartic slot
and never divides by an unknown leading coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Cubic
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem third_integral (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) :
    v ((AffineB.twelfth x.val).coeff 3) ≤ 1 ∧
      v (changeTerm (AffineB.F x.val) (origInput x.val)) ≤ 1 := by
  obtain ⟨h3,hh,hP,hL⟩ := neutral_bounds hc x ht
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hu := monic_bound v (physical_monic x.val) two.le hh hP hL
  refine ⟨?_,hu⟩
  have half_u : v (half (changeTerm (AffineB.F x.val) (origInput x.val))) ≤ 1 := by
    have hu' := hu
    rw [←two_half (changeTerm (AffineB.F x.val) (origInput x.val)),map_mul,two,one_mul] at hu'
    exact hu'
  rw [read_cubic]
  exact v.map_sub_le h3 half_u

omit [CharZero K] [Algebra PencilField K] in
theorem twelfth_three (z : AffineB.Labels K) : (AffineB.twelfth z).coeff 3 = z 30 := by
  simp only [AffineB.twelfth,lin4,lin2,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem third_signed : fractionSign P31 (physical src₁ 30) = -physical src₁ 30 := by
  have e := good_twelfth (signGrade (fractionSign P31)) aligned_physical 3
  change fractionSign P31 ((AffineB.twelfth (physical src₁)).coeff 3) =
    (-1:PencilSource)^3 * (AffineB.twelfth (physical src₁)).coeff 3 at e
  rw [twelfth_three] at e
  simpa only [show (-1:PencilSource)^3 = -1 by ring,neg_one_mul] using e

theorem third_small (hc : CenteredAtZero v) (q : FirstPlaces)
    (hq : retainedAway q) (σ : FirstEmb K) (hs : supports v q σ)
    (ht : Six.bounded v (highCoeffs (original K σ).val)) :
    v ((AffineB.twelfth (original K σ).val).coeff 3) < 1 := by
  have h := (third_integral hc (original K σ) ht).1
  rw [twelfth_three] at h ⊢
  exact (hs.small _).mpr (first_integral_odd_small q hq.1 _ third_signed
    ((original_regular q _).mpr ((hs _).mp h)))

#print axioms third_integral
#print axioms twelfth_three
#print axioms third_signed
#print axioms third_small
end
end MultiplicationBudget.BReflection.GeometricMass.Cubic
