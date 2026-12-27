import BRowSectionUnique

/-! Exact dependence on x before taking any residues. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1100000

lemma cubic_remainder_bound {Y T E : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ 3) :
    (pOf Y (T+E) - pOf Y T + 2*E*vOf Y T).natDegree ≤ 2 := by
  have ht' := ht.add (q:=E) (by omega)
  have hv := v_top hy ht
  have hp := p_bound (Y:=Y) ht
  have hr := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  let z := Y %ₘ T + E*E*vOf Y T - E*pOf Y T
  have hb : z.natDegree ≤ 14 := by
    have h₂ : (E*E).natDegree ≤ 6 := natDegree_mul_le.trans (by omega)
    have h₃ : (E*E*vOf Y T).natDegree ≤ 14 := natDegree_mul_le.trans (by rw [hv.degree];omega)
    have h₄ : (E*pOf Y T).natDegree ≤ 14 := natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (show (Y %ₘ T).natDegree ≤ 14 by omega) h₃)) h₄)
  have hh : pOf Y (T+E) - pOf Y T + 2*E*vOf Y T = z /ₘ (T+E) := by
    have h : z = (Y %ₘ T - ((T+E)*(T+E)-T*T)*vOf Y T - E*pOf Y T) +
        (T+E)*(2*E*vOf Y T) := by unfold z; ring
    rw [h,add_divByMonic,mul_divByMonic_cancel_left _ ht'.monic,
      p_diff_div hy ht he (by decide)]
  rw [hh,natDegree_divByMonic _ ht'.monic,ht'.degree]
  omega

lemma cubic_change {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (a : R) (i : ℕ) :
    (pOf Y (T+C a*X^3)).coeff (i+3) =
      (pOf Y T).coeff (i+3) - 2*a*(vOf Y T).coeff i := by
  have h := coeff_eq_zero_of_natDegree_lt
    ((cubic_remainder_bound hy ht (monomial_bound a 3)).trans_lt (by omega : 2 < i+3))
  have he : 2*(C a*X^3)*vOf Y T = C (2*a)*vOf Y T*X^3 := by
    rw [map_mul,map_ofNat]
    ring
  rw [coeff_add,coeff_sub,he,coeff_mul_X_pow,coeff_C_mul] at h
  linear_combination h

variable [Algebra ℚ R]

theorem actual_original_x_section {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    sectionT Y w = sectionT Y {w with x:=0} -
      C (half (w.x*hOf Y (sectionT Y {w with x:=0})))*X^3 := by
  let v : RowInput R := {w with x:=0}
  let T := sectionT Y v
  let e := w.x*hOf Y T
  let a := -half e
  let E := C a*X^3
  have ht : SectionOK Y v T := sectionT_ok hy v
  have he : E.natDegree ≤ 3 := monomial_bound _ _
  have hv := v_diff_zero hy ht.cent he (by decide)
  have hw := w_diff_eq hy ht.cent he (by decide)
  have hh : hOf Y (T+E)=hOf Y T := by simp only [hOf,hv,hw]
  have hl : lOf Y (T+E)=lOf Y T+E := by
    have h := l_diff_formula hy ht.cent he (by decide)
    rw [hv,sub_self,mul_zero,sub_zero] at h
    linear_combination h
  have hag : 2*a = -e := by rw [show a = -half e from rfl,mul_neg,two_half]
  have ch (i : ℕ) : (pOf Y (T+E)).coeff (i+3) =
      (pOf Y T).coeff (i+3) + e*(vOf Y T).coeff i := by
    rw [show E = C a*X^3 from rfl,cubic_change hy ht.cent a i,hag,neg_mul,sub_neg_eq_add]
  have h11 : (pOf Y T).coeff 11 = 0 := by rw [ht.P11,show v.x=0 from rfl,zero_mul]
  have h9 : (pOf Y T).coeff 9 = 0 := by rw [ht.P9,show v.x=0 from rfl,mul_zero,zero_mul]
  have hT : SectionOK Y w (T+E) := by
    refine ⟨ht.cent.add (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [E,coeff_C_mul,coeff_X_pow,v] using ht.a
    · simpa [E,coeff_C_mul,coeff_X_pow,v] using ht.b
    · simpa [E,coeff_C_mul,coeff_X_pow,v] using ht.d
    · simpa [E,coeff_C_mul,coeff_X_pow] using ht.z4
    · simpa [E,coeff_C_mul,coeff_X_pow] using ht.z0
    · rw [hl];simpa [E,coeff_C_mul,coeff_X_pow] using ht.L7
    · rw [hl];simpa [E,coeff_C_mul,coeff_X_pow,v] using ht.L6
    · rw [hl];simpa [E,coeff_C_mul,coeff_X_pow,v] using ht.L5
    · rw [ch 8,h11,zero_add,(v_top hy ht.cent).top,mul_one,hh]
    · rw [ch 7,ht.P10,(v_top hy ht.cent).prev (by decide),mul_zero,zero_add]
    · rw [ch 6,h9,zero_add,hv,hh]
      unfold e
      ring
  have h := section_agrees hy w hT
  rw [h]
  change T + C (-half e)*X^3 = T-C (half e)*X^3
  rw [map_neg,neg_mul,sub_eq_add_neg]

#print axioms cubic_remainder_bound
#print axioms actual_original_x_section
end
end MultiplicationBudget.BRowBridge
