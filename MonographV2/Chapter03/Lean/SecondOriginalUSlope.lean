import SecondOriginalGap

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

/-- The quotient of the high division at u=0. The residual polynomial
secU has degree at most four and vanishing coefficient at degree three. -/
theorem exact_u_change {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let z := {w with u:=0}
    secS Y w = secS Y z + C w.u*(twelfthGap Y z+secU Y z) +
      C (w.u^2)*(secW Y z + C w.x+C w.x) := by
  let z := {w with u:=0}
  let D := secD Y z
  let Q := secQuot Y z
  let C8 := secC Y z
  let P := twelfthGap Y z
  let A := secS Y z
  let H := secLast Y z
  let U := secU Y z
  let W := secW Y z
  let B := W+C w.x+C w.x
  let J := A + C w.u*(P+U)+C (w.u^2)*B
  have hc : Centered (secC Y w) 8 := secC_center hy w
  have hd : Centered W 4 := w_top hy (section_center _ _)
  have dB : B.natDegree ≤ 4 := bound_add_same
    (bound_add_same hd.degree.le (by rw [natDegree_C];decide)) (by rw [natDegree_C];decide)
  have dP : P.natDegree ≤ 6 := (gap_shape hy z).1
  have dU : U.natDegree ≤ 4 := (secU_support hy z).1
  have dA : A.natDegree ≤ 7 := Nat.le_of_lt_succ (secS_bound hy z)
  have dJ : J.natDegree ≤ 7 := bound_add_same
    (bound_add_same dA ((natDegree_C_mul_le ..).trans (bound_add_same
      (dP.trans (by decide)) (dU.trans (by decide)))))
    ((natDegree_C_mul_le ..).trans (dB.trans (by decide)))
  have he : secC Y w = C8-C w.u := by
    let V := secV Y z
    change V-(C w.x*wbar V W+C w.u) = V-(C w.x*wbar V W+C 0)-C w.u
    rw [map_zero]
    ring
  have hP : P = D-C8*(W+C w.x) := rfl
  have hU : U = H-D-C w.x*C8 := rfl
  have hH : H = C8*B + (P+U) := by
    rw [hP,hU]
    unfold B
    ring
  have hA : A+C8*H=Q := modByMonic_add_div _ _
  have heq : J+secC Y w*(H+C w.u*B)=Q := by
    rw [he,←hA]
    unfold J
    rw [map_pow]
    linear_combination -C w.u*hH
  exact (div_modByMonic_unique (H+C w.u*B) J hc.monic
    ⟨heq,degree_lt_of_bound dJ hc.monic hc.degree (by decide)⟩).2

theorem u_displacement_slots {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let z := {w with u:=0}
    let T := sectionT Y w
    (secS Y w).coeff 6 = (secS Y z).coeff 6+w.f*w.u ∧
    (secS Y w).coeff 5 = (secS Y z).coeff 5+w.g*w.u ∧
    (secS Y w).coeff 3 = (secS Y z).coeff 3+
      ((lOf Y T).coeff 3-w.x*hOf Y T)*w.u := by
  let z := {w with u:=0}
  let W := secW Y z
  let U := secU Y z
  let P := twelfthGap Y z
  let T := sectionT Y w
  have hw : Centered W 4 := w_top hy (section_center _ _)
  have hU : U.natDegree ≤ 4 ∧ U.coeff 3=0 := secU_support hy z
  have eq (i : ℕ) (hi : 4 < i ∨ i=3) :
      (secS Y w).coeff i=(secS Y z).coeff i+P.coeff i*w.u := by
    have hn : i≠0 := by omega
    have hu : U.coeff i=0 := hi.elim (coeff_eq_zero_above hU.1)
      (fun e => e.symm ▸ hU.2)
    have hw0 : W.coeff i=0 := hi.elim (coeff_eq_zero_above hw.degree.le)
      (fun e => e.symm ▸ hw.prev (by decide))
    have h : secS Y w = secS Y z+C w.u*(P+U)+C (w.u^2)*(W+C w.x+C w.x) :=
      exact_u_change hy w
    rw [h]
    simp only [coeff_add,coeff_C_mul,coeff_C,ite_eq_right hn,hu,hw0,mul_zero,add_zero]
    ring
  have hs := (gap_shape hy z).2
  have hp6 : P.coeff 6=w.f := hs.1
  have hp5 : P.coeff 5=w.g := hs.2.1
  have hp3 : P.coeff 3=(lOf Y T).coeff 3-w.x*hOf Y T := hs.2.2
  exact ⟨by rw [eq 6 (by decide),hp6],by rw [eq 5 (by decide),hp5],
    by rw [eq 3 (by decide),hp3]⟩

#print axioms exact_u_change
#print axioms u_displacement_slots
end
end MultiplicationBudget.BRowBridge
