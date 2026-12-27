import SecondOriginalPhysical
import SecondOriginalValuation

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {K Γ : Type} [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

/-- Transfer the ultrametric estimate back to the coefficients of the
physical remainder. It is a bound under the exceptional-scale hypotheses,
before any specialization or inversion of the two displacement variables. -/
theorem physical_shift_bounds (V : Valuation K Γ) {Y : K[X]} (hy : Centered Y 32)
    (w : RowInput K) (hfib : AffineB.F (recover Y w) = Y)
    (hf : 0 < V w.f) (hb : V ((8*w.b-3*Y.coeff 29)/8+1) < 1)
    (hJ : V (shiftedSlope Y w/8 - 5*w.f)=V w.f)
    (h5 : V (5 : K) ≤ 1) (hx : V w.x ≤ 1)
    (hA : V ((secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff 6) ≤ V w.f)
    (hC : V (shiftedConstraint Y {w with c:=0,s:=0,r:=0,u:=0}/8) ≤ V w.f)
    (har : V (((8*w.a-3*Y.coeff 30)/8)*w.r) ≤ V w.f) :
    V w.u ≤ 1 ∧ V (w.x*w.s) ≤ V w.f := by
  let z := {w with c:=0,s:=0,r:=0,u:=0}
  let a := 8*w.a-3*Y.coeff 30
  let b := 8*w.b-3*Y.coeff 29
  have h := (rows_zero_iff hy w).2 hfib
  have r6 : (secS Y w).coeff 6=0 := congrFun h 1
  have r5 : (secS Y w).coeff 5=0 := congrFun h 2
  have r3 : (secS Y w).coeff 3=0 := congrFun h 3
  have hs := actual_second_corrected_shift hy w
  have h3 : shiftedConstraint Y w =
      shiftedConstraint Y z + shiftedSlope Y w*w.u + 5*w.x*(a*w.r+b*w.s) := hs.2.2.1
  have h6 : (secS Y w).coeff 6=(secS Y z).coeff 6+w.f*w.u-w.x*w.s := hs.1
  have h0 : shiftedConstraint Y w=0 := by
    rw [shiftedConstraint,r6,r5,r3]
    ring
  refine corrected_shift_bounds V ((secS Y z).coeff 6) (shiftedConstraint Y z/8)
    w.f w.x w.s (shiftedSlope Y w/8) (a/8) (b/8) w.r w.u hf hb hJ h5 hx hA hC har
    (h6.symm.trans r6) ?_
  calc
    _ = (shiftedConstraint Y z + shiftedSlope Y w*w.u + 5*w.x*(a*w.r+b*w.s))/8 := by ring
    _ = 0 := by rw [←h3,h0,zero_div]

#print axioms physical_shift_bounds
end
end MultiplicationBudget.BRowBridge
