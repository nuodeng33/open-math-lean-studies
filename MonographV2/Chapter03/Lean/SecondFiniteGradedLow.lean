import SecondFiniteGradedHigh
import SecondOriginalXSection
import BRowOutput

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1000000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- Original exact x-dependence of T is a single degree-three correction.
Bounding x*h in the mixed grade therefore suffices even when x is polar. -/
theorem finite_high_section_eta_good (g:Grade R)
    (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g)
    (heta:g.pure 3 (w.x*hOf Y (sectionT Y {w with x:=0}))):
    g.Good (sectionT Y w):=by
  let z:RowInput R:={w with x:=0}
  have hT:=finite_high_section_zero_good g rat0 hy hY z ha hb hd hf hg rfl
  rw [actual_original_x_section hy w]
  apply g.good_sub hT
  apply g.mono
  unfold half
  simpa only [zero_add] using g.mul (rat0 (1/2)) heta

/-- Selected original low rows only see the high coefficients of C8, which
equal the corresponding V coefficients even if x or u is polar. Thus no
integrality assumption on x,u is smuggled into the low-row estimate. -/
theorem finite_low_selected_C_coeff {Y:R[X]} (w:RowInput R)
    (j:ℕ) (hj:4<j∨j=3):
    (secC Y w).coeff j=(secV Y w).coeff j:=by
  let U:=wbar (secV Y w) (secW Y w)
  have hU:Centered U 4:=wbar_top _ _
  have hUj:U.coeff j=0:=by
    rcases hj with hj|rfl
    · exact coeff_eq_zero_of_natDegree_lt (by rw [hU.degree];exact hj)
    · exact hU.prev (by decide)
  change (secV Y w-(C w.x*U+C w.u)).coeff j=(secV Y w).coeff j
  have hj0:j≠0:=by omega
  rw [coeff_sub,coeff_add,coeff_C_mul,hUj,mul_zero,coeff_C,ite_eq_right hj0,add_zero,sub_zero]

/-- True low-row grade bounds, retaining the full physical t,c,s,r shift.
For the constant-pole case use the ORIGINAL intercept w.c=0. This theorem
is structural monic-division grade propagation, not expanded row fitting. -/
theorem finite_low_selected_grade (g:Grade R) {Y:R[X]} (hy:Centered Y 32)
    (hY:g.Good Y) (w:RowInput R) (hT:g.Good (sectionT Y w))
    (ht:g.pure 0 w.t) (hc:g.pure 0 w.c) (hs:g.pure 2 w.s) (hr:g.pure 1 w.r)
    (j:ℕ) (hj:4<j∨j=3):
    g.pure j ((secRsub Y w).coeff j):=by
  have h:=finite_high_graded_div g hy (section_center Y w) hY hT
  have hV:g.Good (secV Y w):=h.1
  have hW:g.Good (secW Y w):=h.2.2.1
  have hD:g.Good (secD Y w):=by
    unfold secD dFactor
    exact g.good_add
      (g.good_add (g.good_add (g.good_add hT (g.good_mul (g.constant ht) hW)) (g.mono hs))
        (by simpa only [pow_one] using g.mono hr)) (g.constant hc)
  have hDc:=secD_center hy w
  have h12:(secD Y w).natDegree%4=0:=by rw [hDc.degree]
  have hR:g.Good (secR Y w):=(g.good_div_mod Y _ hY hD hDc.monic h12).2
  have hb:g.pure 0 (secBeta Y w):=g.period (by decide) (hR 8)
  have hC:g.pure j ((secC Y w).coeff j):=by
    rw [finite_low_selected_C_coeff w j hj]
    exact hV j
  unfold secRsub
  rw [coeff_sub,coeff_C_mul]
  simpa only [sub_eq_add_neg] using g.add (hR j) (g.neg (by simpa only [zero_add] using g.mul hb hC))

#print axioms finite_high_section_eta_good
#print axioms finite_low_selected_grade
end
end MultiplicationBudget.BRowBridge
