import BRowScheme

/-! Exact changes in the last two divisions when only the constant
of the final degree-twelve polynomial is displaced. The quadratic
term survives until the indicated low coefficients are selected. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem constant_twelfth_shift {Y D : R[X]} (hy : Centered Y 32) (hd : Centered D 12) (c : R) :
    Y /ₘ (D+C c) = Y /ₘ D - C c * vOf Y D ∧
    Y %ₘ (D+C c) = Y %ₘ D - C c * pOf Y D + C (c^2) * vOf Y D := by
  have hd' := hd.add (q:=C c) (by simp)
  have hr := rem_bound (p:=Y) hd.monic hd.degree (by decide : 0 < 12)
  have hp : (pOf Y D).natDegree < 12 := p_bound hd
  have hv := v_top hy hd
  have hP : (C c*pOf Y D).natDegree ≤ 11 := (natDegree_C_mul_le ..).trans (by omega)
  have hV : (C (c^2)*vOf Y D).natDegree ≤ 11 := (natDegree_C_mul_le ..).trans (by rw [hv.degree];decide)
  have hdeg : (Y %ₘ D - C c * pOf Y D + C (c^2)*vOf Y D).natDegree ≤ 11 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (show (Y%ₘD).natDegree≤11 by omega) hP)) hV)
  apply div_modByMonic_unique _ _ hd'.monic
  refine ⟨?_,degree_lt_of_bound hdeg hd'.monic hd'.degree (by decide)⟩
  have eq : pOf Y D + D*vOf Y D = Y /ₘ D := modByMonic_add_div _ _
  rw [←eq,map_pow]
  linear_combination v_decompose Y D

variable [Algebra ℚ R]

def constantGap (Y : R[X]) (w : RowInput R) :=
  lowCorr (secV Y w) (secW Y w) w.x (w.u - 2*w.t)

theorem shifted_V {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    vOf Y (secD Y w) = secC Y w + constantGap Y w := by
  have h := sectionT_ok hy w
  have he := (gauge_shift hy h.cent h.L7 w.t w.c w.s w.r).1
  change vOf Y (secD Y w) = secV Y w - C (2*w.t) at he
  rw [he]
  unfold secC cFactor constantGap lowCorr
  rw [map_sub]
  ring

omit [Nontrivial R] in
lemma shifted_D (Y : R[X]) (w : RowInput R) :
    secD Y w = secD Y {w with c:=0} + C w.c := by
  change dFactor (sectionT Y w) (secW Y w) w.t w.c w.s w.r =
    dFactor (sectionT Y w) (secW Y w) w.t 0 w.s w.r + C w.c
  unfold dFactor
  rw [map_zero,add_zero]

omit [Nontrivial R] in
theorem constant_gap_zero (Y : R[X]) (w : RowInput R) (j : ℕ) (hj : 4 < j ∨ j = 3) :
    (constantGap Y w).coeff j=0 := by
  rcases hj with hj|rfl
  · exact coeff_eq_zero_above (lowCorr_bound _ _ _ _) hj
  · exact lowCorr_prev _ _ _ _

theorem actual_original_low_c_affine {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let z := {w with c:=0}
    let P := pOf Y (secD Y z)
    let C8 := secC Y z
    ∀ j : ℕ, 4 < j ∨ j=3 →
      (secRsub Y w).coeff j = (secRsub Y z).coeff j - w.c*(P.coeff j-P.coeff 8*C8.coeff j) := by
  dsimp only
  let z := {w with c:=0}
  let C8 := secC Y z
  let P := pOf Y (secD Y z)
  let V := vOf Y (secD Y z)
  have hv : V.coeff 8=1 := (v_top hy (secD_center hy z)).top
  have h : secR Y w = secR Y z - C w.c*P + C (w.c^2)*V := by
    rw [secR,shifted_D]
    exact (constant_twelfth_shift hy (secD_center hy z) w.c).2
  intro j hj
  have hj' : V.coeff j = C8.coeff j := by
    unfold V C8
    rw [shifted_V hy,coeff_add,constant_gap_zero _ _ j hj,add_zero]
  change (secR Y w-C ((secR Y w).coeff 8)*C8).coeff j =
    (secR Y z-C ((secR Y z).coeff 8)*C8).coeff j - w.c*(P.coeff j-P.coeff 8*C8.coeff j)
  rw [h]
  simp only [coeff_sub,coeff_add,coeff_C_mul,hv,hj']
  ring

#print axioms constant_twelfth_shift
#print axioms shifted_V
#print axioms actual_original_low_c_affine
end
end MultiplicationBudget.BRowBridge
