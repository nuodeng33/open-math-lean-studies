import SecondOriginalConstantShift

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

/-- Exact slope polynomial for the last high remainder as the
constant moves. All four bad slots are constant along this line. -/
theorem actual_high_constant_change {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    secS Y w = secS Y {w with c:=0} - C w.c * constantGap Y w := by
  let z := {w with c:=0}
  let C8 := secC Y z
  let L := constantGap Y z
  have hc := secC_center hy z
  have hq : secQuot Y w = secQuot Y z - C8*C w.c - C w.c*L := by
    have ht := (constant_twelfth_shift hy (secD_center hy z) w.c).1
    rw [shifted_V hy] at ht
    rw [secQuot,shifted_D,ht]
    unfold C8 L secQuot
    ring
  have hs : (C8*C w.c)%ₘ C8 = 0 := (modByMonic_eq_zero_iff_dvd hc.monic).mpr
    (dvd_mul_right _ _)
  have hl : (C w.c*L)%ₘ C8 = C w.c*L := (modByMonic_eq_self_iff hc.monic).mpr
    (degree_lt_of_bound ((natDegree_C_mul_le ..).trans (lowCorr_bound _ _ _ _))
      hc.monic hc.degree (by decide))
  change (secQuot Y w)%ₘ C8 = (secQuot Y z)%ₘ C8 - C w.c*L
  rw [hq,sub_modByMonic,sub_modByMonic,hs,hl,sub_zero]

theorem actual_second_shift_high_slopes {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let p := secS Y {w with c:=0}
    (secS Y w).coeff 7=p.coeff 7 ∧ (secS Y w).coeff 6=p.coeff 6 ∧
    (secS Y w).coeff 5=p.coeff 5 ∧ (secS Y w).coeff 3=p.coeff 3 := by
  have h (j : ℕ) (hj : 4 < j ∨ j=3) :
      (secS Y w).coeff j=(secS Y {w with c:=0}).coeff j := by
    rw [actual_high_constant_change hy w,coeff_sub,coeff_C_mul,constant_gap_zero _ _ j hj,
      mul_zero,sub_zero]
  exact ⟨h 7 (by decide),h 6 (by decide),h 5 (by decide),h 3 (by decide)⟩

#print axioms actual_high_constant_change
#print axioms actual_second_shift_high_slopes
end
end MultiplicationBudget.BRowBridge
