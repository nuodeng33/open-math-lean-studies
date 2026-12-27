import FirstPoleWideOriginal
import FirstPoleWideScale

/-! Return to the first pencil before comparing the two positive sizes. The odd scale is fixed by the section, even if the quartic shift has a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem larger_shift (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let W := secW (AffineB.F x.val) w
    let h := W.coeff 2/2
    let z := w.t⁻¹
    let u := oddScale A.valuation x
    A.valuation w.t < A.valuation w.s ∧ A.valuation w.r≤u ∧
    A.valuation w.c≤A.valuation w.s ∧ A.valuation (W.coeff 1)<u ∧
    A.valuation h≤1 ∧ A.valuation (z*(w.c-h*w.s))≤1 := by
  intro w W h z u
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have a := bounded_section hc x ht
  obtain ⟨e,r,c,d,l⟩ := (original_top x.val).1.sharp a (oddScale_pos _ _) two pole fast
  have hk : 2*h=W.coeff 2 := mul_div_cancel₀ _ two_ne_zero
  refine ⟨e,r,c,l,?_,?_⟩
  · rw [show h=W.coeff 2/2 from rfl,map_div₀,two,div_one]
    exact (a.w 2).1
  have small : A.valuation (w.c-h*w.s) ≤ A.valuation w.t := by
    have eq : 2*(w.c-h*w.s)=2*w.c-W.coeff 2*w.s := by rw [mul_sub,←mul_assoc,hk]
    have bd : A.valuation (2*(w.c-h*w.s))≤A.valuation w.t := by rw [eq];exact d
    rwa [map_mul,two,one_mul] at bd
  have zt : A.valuation z*A.valuation w.t=1 := by
    rw [←map_mul,inv_mul_cancel₀ (A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans pole))),map_one]
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left small zero_le).trans zt.le

#print axioms larger_shift
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
