import SecondOriginalShiftError
import SecondOriginalHConstant
import SecondOriginalXSection

/-! The high coefficients of the remainder of the final twelfth
modulo the shifted octic. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

def twelfthGap (Y : R[X]) (w : RowInput R) :=
  secD Y w - secC Y w * (secW Y w+C w.x)

theorem gap_shape {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let P := twelfthGap Y w
    let T := sectionT Y w
    P.natDegree ≤ 6 ∧ P.coeff 6=w.f ∧ P.coeff 5=w.g ∧
      P.coeff 3=(lOf Y T).coeff 3-w.x*hOf Y T := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  let D := secD Y w
  let U := wbar V W
  let A := lowCorr V W w.x w.u
  let P := twelfthGap Y w
  let L := lOf Y T
  let E := (D-T) + C w.x*A + C w.u*W
  have h : SectionOK Y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy h.cent
  have hw : Centered W 4 := w_top hy h.cent
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (Nat.le_of_lt_succ (l_bound hy h.cent)) h.L7 (by decide)
  have hT : L+V*W=T := modByMonic_add_div _ _
  have hD : D-T=C w.t*W+C w.s*X^2+C w.r*X+C w.c := by
    unfold D secD dFactor T W
    ring
  have eP : P = L - C w.x*(V-W*U) + E := by
    change D - (V-A)*(W+C w.x) = _
    have eA : A = C w.x*U+C w.u := rfl
    unfold E
    rw [eA]
    linear_combination -hT
  have dE : E.natDegree ≤ 4 := bound_add_same
    (bound_add_same (dFactor_delta_bound hw _ _ _ _) ((natDegree_C_mul_le ..).trans
       (lowCorr_bound _ _ _ _))) ((natDegree_C_mul_le ..).trans hw.degree.le)
  have e3 : E.coeff 3=0 := by
    unfold E
    rw [hD]
    have h3 : W.coeff 3 = 0 := hw.prev (by decide)
    have a3 : A.coeff 3=0 := lowCorr_prev _ _ _ _
    norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,h3,a3]
  have hV : (V-W*U).natDegree ≤ 4 ∧ (V-W*U).coeff 3 = hOf Y T := wbar_mul_slots hv hw
  have dB : (C w.x*(V-W*U)).natDegree ≤ 4 := (natDegree_C_mul_le ..).trans hV.1
  have eq (i : ℕ) (hi : 4 < i) : P.coeff i=L.coeff i := by
    rw [eP,coeff_add,coeff_sub,coeff_eq_zero_above dB hi,coeff_eq_zero_above dE hi,sub_zero,add_zero]
  refine ⟨?_,(eq _ (by decide)).trans h.L6,(eq _ (by decide)).trans h.L5,?_⟩
  · change P.natDegree ≤ 6
    rw [eP]
    exact bound_add_same (bound_sub_same hL (dB.trans (by decide))) (dE.trans (by decide))
  · change P.coeff 3 = L.coeff 3 - w.x*hOf Y T
    rw [eP,coeff_add,coeff_sub,coeff_C_mul,hV.2,e3,add_zero]

theorem zero_section_shifts {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let Z := sectionT Y {w with x:=0}
    let q := w.x*hOf Y Z
    hOf Y T = hOf Y Z ∧ vOf Y T = vOf Y Z ∧ wOf Y T = wOf Y Z ∧
    (lOf Y T).coeff 3=(lOf Y Z).coeff 3-half q ∧
    (pOf Y T).coeff 7=(pOf Y Z).coeff 7+q*(vOf Y Z).coeff 4 := by
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let q := w.x*hOf Y Z
  let E := C (-half q)*X^3
  have he : E.natDegree ≤ 3 := monomial_bound _ _
  have hz : Centered Z 12 := section_center _ _
  have ht : T = Z+E := by
    rw [show T=sectionT Y w from rfl,actual_original_x_section hy w]
    change Z-C (half q)*X^3=Z+C (-half q)*X^3
    rw [map_neg,neg_mul,sub_eq_add_neg]
  have hv := v_diff_zero hy hz he (by decide)
  have hw := w_diff_eq hy hz he (by decide)
  have hL := l_diff_formula hy hz he (by decide)
  rw [hv,sub_self,mul_zero,sub_zero] at hL
  have hℓ : lOf Y (Z+E) = lOf Y Z + E := by linear_combination hL
  dsimp only
  rw [show sectionT Y w=Z+E from ht]
  refine ⟨by unfold hOf;rw [hv,hw],hv,hw,?_,?_⟩
  · rw [hℓ,coeff_add,show E.coeff 3 = -half q from monomial_coeff _ _,sub_eq_add_neg]
  · change (pOf Y (Z+C (-half q)*X^3)).coeff (4+3)=(pOf Y Z).coeff 7+q*(vOf Y Z).coeff 4
    rw [cubic_change hy hz,mul_neg,two_half,neg_mul,sub_neg_eq_add]

#print axioms gap_shape
#print axioms zero_section_shifts
end
end MultiplicationBudget.BRowBridge
