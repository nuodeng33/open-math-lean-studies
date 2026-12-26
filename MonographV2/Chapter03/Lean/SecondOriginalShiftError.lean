import SecondOriginalConstantShift

/-! High-slot comparison by division with a displaced twelfth.
The discarded part below each threshold is an explicit quotient. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

omit [Nontrivial R] in
theorem twelfth_displacement (Y T E : R[X]) (hd : Centered (T+E) 12) :
    Y/ₘ(T+E) - Y/ₘT + E*vOf Y T = (Y%ₘT - E*pOf Y T + E*E*vOf Y T)/ₘ(T+E) := by
  have hp : pOf Y T + T*vOf Y T = Y/ₘT := modByMonic_add_div _ _
  have he : Y%ₘT - E*pOf Y T + E*E*vOf Y T =
      Y - (T+E)*(Y/ₘT-E*vOf Y T) := by
    rw [←hp]
    linear_combination v_decompose Y T
  rw [he,sub_divByMonic,mul_divByMonic_cancel_left _ hd.monic]
  ring

theorem twelfth_displacement_bound {Y T E : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k b : ℕ} (he : E.natDegree ≤ k) (hk : k ≤ 4) (hs : 11+k ≤ 12+b) (hv : 8+k+k ≤ 12+b) :
    (Y/ₘ(T+E)-Y/ₘT+E*vOf Y T).natDegree ≤ b := by
  have hd := ht.add (q:=E) (by omega)
  have hr := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hp : (pOf Y T).natDegree < 12 := p_bound ht
  have ht₀ := v_top hy ht
  have h₁ : (E*pOf Y T).natDegree ≤ 12+b := natDegree_mul_le.trans (by omega)
  have h₂ : (E*E).natDegree ≤ k+k := natDegree_mul_le.trans (by omega)
  have h₃ : (E*E*vOf Y T).natDegree ≤ 12+b := natDegree_mul_le.trans (by rw [ht₀.degree];omega)
  have h₄ : (Y%ₘT-E*pOf Y T+E*E*vOf Y T).natDegree ≤ 12+b :=
    bound_add_same (bound_sub_same (by omega) h₁) h₃
  rw [twelfth_displacement _ _ _ hd,natDegree_divByMonic _ hd.monic,hd.degree]
  omega

variable [Algebra ℚ R]

theorem shifted_P7 {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let V := secV Y w
    (pOf Y (secD Y w)).coeff 7 = (pOf Y T).coeff 7 - 2*w.s*V.coeff 5 - 2*w.r*V.coeff 6 := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  let D := secD Y w
  let E := D-T
  have h : SectionOK Y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy h.cent
  have hw : Centered W 4 := w_top hy h.cent
  have he : E.natDegree ≤ 4 := dFactor_delta_bound hw _ _ _ _
  have hd : T+E=D := by unfold E;ring
  have ht : (Y/ₘD-Y/ₘT+E*V).natDegree ≤ 4 := by
    have hd' := twelfth_displacement_bound (b:=4) hy h.cent he le_rfl (by decide) (by decide)
    rw [hd] at hd'
    exact hd'
  have hVd : vOf Y D=V-C (2*w.t) := (gauge_shift hy h.cent h.L7 w.t w.c w.s w.r).1
  have hD : pOf Y D+D*vOf Y D=Y/ₘD := modByMonic_add_div _ _
  have hT : pOf Y T+T*V=Y/ₘT := modByMonic_add_div _ _
  have hP : Y/ₘD-Y/ₘT+E*V = pOf Y D - pOf Y T + 2*(E*V)-C (2*w.t)*D := by
    rw [←hD,←hT,hVd]
    unfold E
    ring
  have hE : E = C w.t*W + C w.s*X^2+C w.r*X+C w.c := by
    unfold E D secD dFactor T W
    ring
  have hWV : (W*V).coeff 7=T.coeff 7 := by
    have et : lOf Y T+V*W=T := modByMonic_add_div _ _
    have ee := congrArg (fun p : R[X] => p.coeff 7) et
    change (lOf Y T+V*W).coeff 7=T.coeff 7 at ee
    rw [coeff_add,h.L7,zero_add,mul_comm V W] at ee
    exact ee
  have hev : (E*V).coeff 7=w.t*T.coeff 7+w.s*V.coeff 5+w.r*V.coeff 6 := by
    rw [hE]
    simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul,hWV]
    rw [show (7:ℕ)=2+5 by decide,coeff_X_pow_mul]
    change w.t*T.coeff 7 + w.s*V.coeff 5 + w.r*(X*V).coeff 7 + w.c*V.coeff 7=_
    rw [coeff_X_mul,hv.prev (by decide),mul_zero,add_zero]
  have h7 : D.coeff 7=T.coeff 7 := dFactor_high hw _ _ _ _ (by decide)
  have herr := coeff_eq_zero_above ht (by decide : 4 < 7)
  rw [hP,coeff_sub,coeff_add,coeff_sub,two_mul,coeff_add,coeff_C_mul,
    hev,h7] at herr
  change (pOf Y D).coeff 7=(pOf Y T).coeff 7-2*w.s*V.coeff 5-2*w.r*V.coeff 6
  linear_combination herr

#print axioms twelfth_displacement_bound
#print axioms shifted_P7
end
end MultiplicationBudget.BRowBridge
